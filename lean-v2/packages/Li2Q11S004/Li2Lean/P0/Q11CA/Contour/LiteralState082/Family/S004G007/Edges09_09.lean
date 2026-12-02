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
def q11EdgeS004G007082F00U : Rat := ((587576379641656456341 : Rat) / 217999941800047045000)
def q11EdgeS004G007082F00LogArgument : Rat := ((364124700871521337506255746442089639108281 : Rat) / 47523974624823898854523964213232025000000)
def q11EdgeS004G007082F00AtanArgument : Rat := ((587576379641656456341 : Rat) / 137399777870000000000)
theorem q11EdgeS004G007082F00U_exact : q11EdgeS004G007082X + frequencyEdge 0 = q11EdgeS004G007082F00U := by
  have hBridge1 : q11EdgeS004G007082X = N3.frac (478576408741632933841) (217999941800047045000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (217999941800047045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (217999941800047045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((478576408741632933841 : Int) * 2 + (1 : Int) * 217999941800047045000) * (217999941800047045000 : Int) = (587576379641656456341 : Int) * 217999941800047045000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G007082X + frequencyEdge 0) = N3.frac (587576379641656456341) (217999941800047045000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G007082F00U = N3.frac (587576379641656456341) (217999941800047045000) := rfl
  have hInt9 : (217999941800047045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (217999941800047045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (587576379641656456341 : Int) * 217999941800047045000 = (587576379641656456341 : Int) * 217999941800047045000 := rfl
  have hBridge12 : (q11EdgeS004G007082X + frequencyEdge 0) = q11EdgeS004G007082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G007082F00LogArgument_exact : q11EdgeS004G007082F00U ^ 2 + q11EdgeS004G007082Y ^ 2 = q11EdgeS004G007082F00LogArgument := by
  have hBridge1 : q11EdgeS004G007082F00U = N3.frac (587576379641656456341) (217999941800047045000) := rfl
  have hInt2 : (217999941800047045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (217999941800047045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (47523974624823898854523964213232025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (587576379641656456341 : Int) * (587576379641656456341 : Int) * (47523974624823898854523964213232025000000 : Int) = (345246001912795995769355746442089639108281 : Int) * 217999941800047045000 * 217999941800047045000 := rfl
  have hBridge6 : (q11EdgeS004G007082F00U * q11EdgeS004G007082F00U) = N3.frac (345246001912795995769355746442089639108281) (47523974624823898854523964213232025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082F00U ^ 2) = (q11EdgeS004G007082F00U * q11EdgeS004G007082F00U) := pow_two q11EdgeS004G007082F00U
  have hBridge8 : (q11EdgeS004G007082F00U ^ 2) = N3.frac (345246001912795995769355746442089639108281) (47523974624823898854523964213232025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((345246001912795995769355746442089639108281 : Int) * 1900958984992955954180958568529281 + (755147958349013669476000000000000 : Int) * 47523974624823898854523964213232025000000) * (47523974624823898854523964213232025000000 : Int) = (364124700871521337506255746442089639108281 : Int) * 47523974624823898854523964213232025000000 * 1900958984992955954180958568529281 := rfl
  have hBridge21 : ((q11EdgeS004G007082F00U ^ 2) + (q11EdgeS004G007082Y ^ 2)) = N3.frac (364124700871521337506255746442089639108281) (47523974624823898854523964213232025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G007082F00LogArgument = N3.frac (364124700871521337506255746442089639108281) (47523974624823898854523964213232025000000) := rfl
  have hInt23 : (47523974624823898854523964213232025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (47523974624823898854523964213232025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (364124700871521337506255746442089639108281 : Int) * 47523974624823898854523964213232025000000 = (364124700871521337506255746442089639108281 : Int) * 47523974624823898854523964213232025000000 := rfl
  have hBridge26 : ((q11EdgeS004G007082F00U ^ 2) + (q11EdgeS004G007082Y ^ 2)) = q11EdgeS004G007082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G007082F00AtanArgument_exact : q11EdgeS004G007082F00U / q11EdgeS004G007082Y = q11EdgeS004G007082F00AtanArgument := by
  have hBridge1 : q11EdgeS004G007082F00U = N3.frac (587576379641656456341) (217999941800047045000) := rfl
  have hBridge2 : q11EdgeS004G007082Y = N3.frac (27479955574000000) (43599988360009409) := rfl
  have hInt3 : (217999941800047045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (43599988360009409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137399777870000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (27479955574000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (587576379641656456341 : Int) * 43599988360009409 * (137399777870000000000 : Int) = (587576379641656456341 : Int) * 217999941800047045000 * (27479955574000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G007082F00U / q11EdgeS004G007082Y) = N3.frac (587576379641656456341) (137399777870000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G007082F00AtanArgument = N3.frac (587576379641656456341) (137399777870000000000) := rfl
  have hInt10 : (137399777870000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137399777870000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (587576379641656456341 : Int) * 137399777870000000000 = (587576379641656456341 : Int) * 137399777870000000000 := rfl
  have hBridge13 : (q11EdgeS004G007082F00U / q11EdgeS004G007082Y) = q11EdgeS004G007082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G007082F00LogK : Int := 3
def q11EdgeS004G007082F00LogDown : Rat := ((526522857317 : Rat) / 549755813888)
def q11EdgeS004G007082F00LogUp : Rat := ((1053045714635 : Rat) / 1099511627776)
def q11EdgeS004G007082F00LogY : Rat := ((-23232956571 : Rat) / 1076278671205)
theorem q11EdgeS004G007082F00LogK_exact : logRed q11EdgeS004G007082F00LogArgument = q11EdgeS004G007082F00LogK := by
  have hBridge1 : q11EdgeS004G007082F00LogArgument = N3.frac (364124700871521337506255746442089639108281) (47523974624823898854523964213232025000000) := rfl
  have hInt2 : (47523974624823898854523964213232025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (22664566689360405569260366502154499658121 : Int) * 364124700871521337506255746442089639108281 + (-173654005821205763978921158254943953303272 : Int) * 47523974624823898854523964213232025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G007082F00LogArgument.num = (364124700871521337506255746442089639108281 : Int) ∧ q11EdgeS004G007082F00LogArgument.den = (47523974624823898854523964213232025000000 : Nat) := N3.canonical hInt2 (22664566689360405569260366502154499658121) (-173654005821205763978921158254943953303272) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 364124700871521337506255746442089639108281 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (364124700871521337506255746442089639108281 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 364124700871521337506255746442089639108281 = 138 := N3.log2 hInt5 hInt6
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
  have hInt21 : (364124700871521337506255746442089639108281 : Int) * 1 * (380191796998591190836191713705856200000000 : Int) = (364124700871521337506255746442089639108281 : Int) * 47523974624823898854523964213232025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS004G007082F00LogArgument / pow2z (3 : Int)) = N3.frac (364124700871521337506255746442089639108281) (380191796998591190836191713705856200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (380191796998591190836191713705856200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 380191796998591190836191713705856199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (364124700871521337506255746442089639108281 : Int) * 3 ≤ (4 : Int) * 380191796998591190836191713705856200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 428393085379800750825999615497155882675157 rfl
  have hBridge42 : (q11EdgeS004G007082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (380191796998591190836191713705856200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 380191796998591190836191713705856199999999 rfl
  have hInt45 : (2 : Int) * 380191796998591190836191713705856200000000 ≤ (364124700871521337506255746442089639108281 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 331990508617381630846383811914556517324843 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G007082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (138 : Int) - 135 = 3 := rfl
  have he : (Nat.log2 q11EdgeS004G007082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G007082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 364124700871521337506255746442089639108281 : Int) - (Nat.log2 47523974624823898854523964213232025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G007082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS004G007082F00LogDown_exact : rdn (q11EdgeS004G007082F00LogArgument / pow2z q11EdgeS004G007082F00LogK) = q11EdgeS004G007082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G007082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS004G007082F00LogK]
  have hBridge8 : pow2z q11EdgeS004G007082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082F00LogArgument = N3.frac (364124700871521337506255746442089639108281) (47523974624823898854523964213232025000000) := rfl
  have hInt10 : (47523974624823898854523964213232025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (380191796998591190836191713705856200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (364124700871521337506255746442089639108281 : Int) * 1 * (380191796998591190836191713705856200000000 : Int) = (364124700871521337506255746442089639108281 : Int) * 47523974624823898854523964213232025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS004G007082F00LogArgument / pow2z q11EdgeS004G007082F00LogK) = N3.frac (364124700871521337506255746442089639108281) (380191796998591190836191713705856200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (380191796998591190836191713705856200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1053045714634 : Int) * 380191796998591190836191713705856200000000 ≤ (364124700871521337506255746442089639108281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 329394797705361163083425015010800631213056 rfl
  have hInt18 : (364124700871521337506255746442089639108281 : Int) * 1099511627776 < ((1053045714634 : Int)+1) * 380191796998591190836191713705856200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50796999293230027752766698695055568786943 rfl
  have hBridge19 : (rdn (q11EdgeS004G007082F00LogArgument / pow2z q11EdgeS004G007082F00LogK)) = N3.frac (1053045714634) 1099511627776 := root129_rdn_cert (1053045714634 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G007082F00LogDown = N3.frac (526522857317) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1053045714634 : Int) * 549755813888 = (526522857317 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G007082F00LogArgument / pow2z q11EdgeS004G007082F00LogK)) = q11EdgeS004G007082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G007082F00LogUp_exact : rup (q11EdgeS004G007082F00LogArgument / pow2z q11EdgeS004G007082F00LogK) = q11EdgeS004G007082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G007082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS004G007082F00LogK]
  have hBridge8 : pow2z q11EdgeS004G007082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082F00LogArgument = N3.frac (364124700871521337506255746442089639108281) (47523974624823898854523964213232025000000) := rfl
  have hInt10 : (47523974624823898854523964213232025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (380191796998591190836191713705856200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (364124700871521337506255746442089639108281 : Int) * 1 * (380191796998591190836191713705856200000000 : Int) = (364124700871521337506255746442089639108281 : Int) * 47523974624823898854523964213232025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS004G007082F00LogArgument / pow2z q11EdgeS004G007082F00LogK) = N3.frac (364124700871521337506255746442089639108281) (380191796998591190836191713705856200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (380191796998591190836191713705856200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1053045714635 : Int)-1) * 380191796998591190836191713705856200000000 < (364124700871521337506255746442089639108281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 329394797705361163083425015010800631213055 rfl
  have hInt18 : (364124700871521337506255746442089639108281 : Int) * 1099511627776 ≤ (1053045714635 : Int) * 380191796998591190836191713705856200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50796999293230027752766698695055568786944 rfl
  have hBridge19 : (rup (q11EdgeS004G007082F00LogArgument / pow2z q11EdgeS004G007082F00LogK)) = N3.frac (1053045714635) 1099511627776 := root129_rup_cert (1053045714635 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G007082F00LogUp = N3.frac (1053045714635) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1053045714635 : Int) * 1099511627776 = (1053045714635 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G007082F00LogArgument / pow2z q11EdgeS004G007082F00LogK)) = q11EdgeS004G007082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G007082F00LogY_exact : logCoordinate q11EdgeS004G007082F00LogDown = q11EdgeS004G007082F00LogY := by
  have hBridge1 : q11EdgeS004G007082F00LogDown = N3.frac (526522857317) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((526522857317 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-23232956571 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G007082F00LogDown - (1 : Rat)) = N3.frac (-23232956571) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((526522857317 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1076278671205 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G007082F00LogDown + (1 : Rat)) = N3.frac (1076278671205) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1076278671205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1076278671205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-23232956571 : Int) * 549755813888 * (1076278671205 : Int) = (-23232956571 : Int) * 549755813888 * (1076278671205 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G007082F00LogDown - (1 : Rat)) / (q11EdgeS004G007082F00LogDown + (1 : Rat))) = N3.frac (-23232956571) (1076278671205) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G007082F00LogDown = ((q11EdgeS004G007082F00LogDown - (1 : Rat)) / (q11EdgeS004G007082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G007082F00LogDown = N3.frac (-23232956571) (1076278671205) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G007082F00LogY = N3.frac (-23232956571) (1076278671205) := rfl
  have hInt23 : (1076278671205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1076278671205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-23232956571 : Int) * 1076278671205 = (-23232956571 : Int) * 1076278671205 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G007082F00LogDown = q11EdgeS004G007082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G007082F00LogH0 : Rat := ((14602016965247052313462580888974240115764038282194810215814654323895685437041546688918080047228009832178648384056655026612 : Rat) / 14599748641380586160296842229813803369222926427126846797493110698008214416021449847292846123577767969956837903328193359375)
def q11EdgeS004G007082F00LogH1 : Rat := ((12607162647941751194474893758065518098168177406459757492390189146458586355842700619334249572708871 : Rat) / 37810913135917202170803786651616550722633783877552926755373092827567836164027208368843439508203125)
def q11EdgeS004G007082F00LogH2 : Rat := ((2176812469141920127482227994549143175951382400324905989898898207619918752 : Rat) / 10880439621022921119523124316225069023297718278711445131307176897595109375)
def q11EdgeS004G007082F00LogH3 : Rat := ((1342320939523680120663146196477603297580139490997 : Rat) / 9392841102872272323278144629816477347823381204375)
def q11EdgeS004G007082F00LogH4 : Rat := ((1158817408312552291488604 : Rat) / 10425382002817204465368225)
def q11EdgeS004G007082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G007082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G007082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G007082F00LogP1 : Rat := ((539770271029972078041 : Rat) / 1158375778090800496152025)
def q11EdgeS004G007082F00LogP2 : Rat := ((291351945487769514374145763684095794397681 : Rat) / 1341834443267467474754020661402353906831911600625)
def q11EdgeS004G007082F00LogP3 : Rat := ((157263118581043001206827659953108913433845817961758185521422921 : Rat) / 1554348517288988731360446330889295574756816896958777875901025271085015625)
def q11EdgeS004G007082F00LogP4 : Rat := ((84885956139508218687144751078533341302854488487446823582078022263800235065578177761 : Rat) / 1800519673138914389085894602457930986792084946550139369303480610836563626858438493754449500390625)
def q11EdgeS004G007082F00LogP5 : Rat := ((45818915552060673509485629919739480960366580549785195408000337065715088023452391916360797127639262646201 : Rat) / 2085678377340083737185263175687686195603275203875263828213301528286887773717349978184692303368252567136691129046884765625)
def q11EdgeS004G007082F00LogP6 : Rat := ((24731688465835192461337930637176812541098885732433824697370772068607398809495669504002376328127149745002663508598632544172241 : Rat) / 2415999313198477701123156780605055952240370775574168253584804498379676188128657838065661230228950959144209470124226989692419644116946406494140625)
theorem q11EdgeS004G007082F00LogH6_exact : hsum (q11EdgeS004G007082F00LogY ^ 2) 6 0 = q11EdgeS004G007082F00LogH6 := by
  have hBridge1 : q11EdgeS004G007082F00LogY = N3.frac (-23232956571) (1076278671205) := rfl
  have hInt2 : (1076278671205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1076278671205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1158375778090800496152025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-23232956571 : Int) * (-23232956571 : Int) * (1158375778090800496152025 : Int) = (539770271029972078041 : Int) * 1076278671205 * 1076278671205 := rfl
  have hBridge6 : (q11EdgeS004G007082F00LogY * q11EdgeS004G007082F00LogY) = N3.frac (539770271029972078041) (1158375778090800496152025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082F00LogY ^ 2) = (q11EdgeS004G007082F00LogY * q11EdgeS004G007082F00LogY) := pow_two q11EdgeS004G007082F00LogY
  have hBridge8 : (q11EdgeS004G007082F00LogY ^ 2) = N3.frac (539770271029972078041) (1158375778090800496152025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G007082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G007082F00LogH5_exact : hsum (q11EdgeS004G007082F00LogY ^ 2) 5 1 = q11EdgeS004G007082F00LogH5 := by
  have hBridge1 : q11EdgeS004G007082F00LogY = N3.frac (-23232956571) (1076278671205) := rfl
  have hInt2 : (1076278671205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1076278671205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1158375778090800496152025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-23232956571 : Int) * (-23232956571 : Int) * (1158375778090800496152025 : Int) = (539770271029972078041 : Int) * 1076278671205 * 1076278671205 := rfl
  have hBridge6 : (q11EdgeS004G007082F00LogY * q11EdgeS004G007082F00LogY) = N3.frac (539770271029972078041) (1158375778090800496152025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082F00LogY ^ 2) = (q11EdgeS004G007082F00LogY * q11EdgeS004G007082F00LogY) := pow_two q11EdgeS004G007082F00LogY
  have hBridge8 : (q11EdgeS004G007082F00LogY ^ 2) = N3.frac (539770271029972078041) (1158375778090800496152025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G007082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1158375778090800496152025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (539770271029972078041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1158375778090800496152025 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G007082F00LogY ^ 2) * q11EdgeS004G007082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G007082F00LogY ^ 2) * q11EdgeS004G007082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G007082F00LogY ^ 2) * q11EdgeS004G007082F00LogH6)) = q11EdgeS004G007082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G007082F00LogY ^ 2) 5 0 q11EdgeS004G007082F00LogH6 q11EdgeS004G007082F00LogH5 q11EdgeS004G007082F00LogH6_exact hBridge32
theorem q11EdgeS004G007082F00LogH4_exact : hsum (q11EdgeS004G007082F00LogY ^ 2) 4 2 = q11EdgeS004G007082F00LogH4 := by
  have hBridge1 : q11EdgeS004G007082F00LogY = N3.frac (-23232956571) (1076278671205) := rfl
  have hInt2 : (1076278671205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1076278671205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1158375778090800496152025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-23232956571 : Int) * (-23232956571 : Int) * (1158375778090800496152025 : Int) = (539770271029972078041 : Int) * 1076278671205 * 1076278671205 := rfl
  have hBridge6 : (q11EdgeS004G007082F00LogY * q11EdgeS004G007082F00LogY) = N3.frac (539770271029972078041) (1158375778090800496152025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082F00LogY ^ 2) = (q11EdgeS004G007082F00LogY * q11EdgeS004G007082F00LogY) := pow_two q11EdgeS004G007082F00LogY
  have hBridge8 : (q11EdgeS004G007082F00LogY ^ 2) = N3.frac (539770271029972078041) (1158375778090800496152025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082F00LogH4 = N3.frac (1158817408312552291488604) (10425382002817204465368225) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G007082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1158375778090800496152025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1158375778090800496152025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (539770271029972078041 : Int) * (1 : Int) * (1158375778090800496152025 : Int) = (49070024639088370731 : Int) * 1158375778090800496152025 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G007082F00LogY ^ 2) * q11EdgeS004G007082F00LogH5) = N3.frac (49070024639088370731) (1158375778090800496152025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1158375778090800496152025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10425382002817204465368225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1158375778090800496152025 + (49070024639088370731 : Int) * 9) * (10425382002817204465368225 : Int) = (1158817408312552291488604 : Int) * 9 * 1158375778090800496152025 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G007082F00LogY ^ 2) * q11EdgeS004G007082F00LogH5)) = N3.frac (1158817408312552291488604) (10425382002817204465368225) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10425382002817204465368225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10425382002817204465368225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1158817408312552291488604 : Int) * 10425382002817204465368225 = (1158817408312552291488604 : Int) * 10425382002817204465368225 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G007082F00LogY ^ 2) * q11EdgeS004G007082F00LogH5)) = q11EdgeS004G007082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G007082F00LogY ^ 2) 4 1 q11EdgeS004G007082F00LogH5 q11EdgeS004G007082F00LogH4 q11EdgeS004G007082F00LogH5_exact hBridge32
theorem q11EdgeS004G007082F00LogH3_exact : hsum (q11EdgeS004G007082F00LogY ^ 2) 3 3 = q11EdgeS004G007082F00LogH3 := by
  have hBridge1 : q11EdgeS004G007082F00LogY = N3.frac (-23232956571) (1076278671205) := rfl
  have hInt2 : (1076278671205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1076278671205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1158375778090800496152025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-23232956571 : Int) * (-23232956571 : Int) * (1158375778090800496152025 : Int) = (539770271029972078041 : Int) * 1076278671205 * 1076278671205 := rfl
  have hBridge6 : (q11EdgeS004G007082F00LogY * q11EdgeS004G007082F00LogY) = N3.frac (539770271029972078041) (1158375778090800496152025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082F00LogY ^ 2) = (q11EdgeS004G007082F00LogY * q11EdgeS004G007082F00LogY) := pow_two q11EdgeS004G007082F00LogY
  have hBridge8 : (q11EdgeS004G007082F00LogY ^ 2) = N3.frac (539770271029972078041) (1158375778090800496152025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082F00LogH3 = N3.frac (1342320939523680120663146196477603297580139490997) (9392841102872272323278144629816477347823381204375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G007082F00LogH4 = N3.frac (1158817408312552291488604) (10425382002817204465368225) := rfl
  have hInt19 : (1158375778090800496152025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10425382002817204465368225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1341834443267467474754020661402353906831911600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (539770271029972078041 : Int) * (1158817408312552291488604 : Int) * (1341834443267467474754020661402353906831911600625 : Int) = (69499465173235129875076439321341535461127196 : Int) * 1158375778090800496152025 * 10425382002817204465368225 := rfl
  have hBridge23 : ((q11EdgeS004G007082F00LogY ^ 2) * q11EdgeS004G007082F00LogH4) = N3.frac (69499465173235129875076439321341535461127196) (1341834443267467474754020661402353906831911600625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1341834443267467474754020661402353906831911600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9392841102872272323278144629816477347823381204375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1341834443267467474754020661402353906831911600625 + (69499465173235129875076439321341535461127196 : Int) * 7) * (9392841102872272323278144629816477347823381204375 : Int) = (1342320939523680120663146196477603297580139490997 : Int) * 7 * 1341834443267467474754020661402353906831911600625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G007082F00LogY ^ 2) * q11EdgeS004G007082F00LogH4)) = N3.frac (1342320939523680120663146196477603297580139490997) (9392841102872272323278144629816477347823381204375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9392841102872272323278144629816477347823381204375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9392841102872272323278144629816477347823381204375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1342320939523680120663146196477603297580139490997 : Int) * 9392841102872272323278144629816477347823381204375 = (1342320939523680120663146196477603297580139490997 : Int) * 9392841102872272323278144629816477347823381204375 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G007082F00LogY ^ 2) * q11EdgeS004G007082F00LogH4)) = q11EdgeS004G007082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G007082F00LogY ^ 2) 3 2 q11EdgeS004G007082F00LogH4 q11EdgeS004G007082F00LogH3 q11EdgeS004G007082F00LogH4_exact hBridge32
theorem q11EdgeS004G007082F00LogH2_exact : hsum (q11EdgeS004G007082F00LogY ^ 2) 2 4 = q11EdgeS004G007082F00LogH2 := by
  have hBridge1 : q11EdgeS004G007082F00LogY = N3.frac (-23232956571) (1076278671205) := rfl
  have hInt2 : (1076278671205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1076278671205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1158375778090800496152025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-23232956571 : Int) * (-23232956571 : Int) * (1158375778090800496152025 : Int) = (539770271029972078041 : Int) * 1076278671205 * 1076278671205 := rfl
  have hBridge6 : (q11EdgeS004G007082F00LogY * q11EdgeS004G007082F00LogY) = N3.frac (539770271029972078041) (1158375778090800496152025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082F00LogY ^ 2) = (q11EdgeS004G007082F00LogY * q11EdgeS004G007082F00LogY) := pow_two q11EdgeS004G007082F00LogY
  have hBridge8 : (q11EdgeS004G007082F00LogY ^ 2) = N3.frac (539770271029972078041) (1158375778090800496152025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082F00LogH2 = N3.frac (2176812469141920127482227994549143175951382400324905989898898207619918752) (10880439621022921119523124316225069023297718278711445131307176897595109375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G007082F00LogH3 = N3.frac (1342320939523680120663146196477603297580139490997) (9392841102872272323278144629816477347823381204375) := rfl
  have hInt19 : (1158375778090800496152025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9392841102872272323278144629816477347823381204375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10880439621022921119523124316225069023297718278711445131307176897595109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (539770271029972078041 : Int) * (1342320939523680120663146196477603297580139490997 : Int) * (10880439621022921119523124316225069023297718278711445131307176897595109375 : Int) = (724544937335903577603131304129371291838744582616963637462828100896877 : Int) * 1158375778090800496152025 * 9392841102872272323278144629816477347823381204375 := rfl
  have hBridge23 : ((q11EdgeS004G007082F00LogY ^ 2) * q11EdgeS004G007082F00LogH3) = N3.frac (724544937335903577603131304129371291838744582616963637462828100896877) (10880439621022921119523124316225069023297718278711445131307176897595109375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10880439621022921119523124316225069023297718278711445131307176897595109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10880439621022921119523124316225069023297718278711445131307176897595109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10880439621022921119523124316225069023297718278711445131307176897595109375 + (724544937335903577603131304129371291838744582616963637462828100896877 : Int) * 5) * (10880439621022921119523124316225069023297718278711445131307176897595109375 : Int) = (2176812469141920127482227994549143175951382400324905989898898207619918752 : Int) * 5 * 10880439621022921119523124316225069023297718278711445131307176897595109375 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G007082F00LogY ^ 2) * q11EdgeS004G007082F00LogH3)) = N3.frac (2176812469141920127482227994549143175951382400324905989898898207619918752) (10880439621022921119523124316225069023297718278711445131307176897595109375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10880439621022921119523124316225069023297718278711445131307176897595109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10880439621022921119523124316225069023297718278711445131307176897595109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2176812469141920127482227994549143175951382400324905989898898207619918752 : Int) * 10880439621022921119523124316225069023297718278711445131307176897595109375 = (2176812469141920127482227994549143175951382400324905989898898207619918752 : Int) * 10880439621022921119523124316225069023297718278711445131307176897595109375 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G007082F00LogY ^ 2) * q11EdgeS004G007082F00LogH3)) = q11EdgeS004G007082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G007082F00LogY ^ 2) 2 3 q11EdgeS004G007082F00LogH3 q11EdgeS004G007082F00LogH2 q11EdgeS004G007082F00LogH3_exact hBridge32
theorem q11EdgeS004G007082F00LogH1_exact : hsum (q11EdgeS004G007082F00LogY ^ 2) 1 5 = q11EdgeS004G007082F00LogH1 := by
  have hBridge1 : q11EdgeS004G007082F00LogY = N3.frac (-23232956571) (1076278671205) := rfl
  have hInt2 : (1076278671205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1076278671205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1158375778090800496152025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-23232956571 : Int) * (-23232956571 : Int) * (1158375778090800496152025 : Int) = (539770271029972078041 : Int) * 1076278671205 * 1076278671205 := rfl
  have hBridge6 : (q11EdgeS004G007082F00LogY * q11EdgeS004G007082F00LogY) = N3.frac (539770271029972078041) (1158375778090800496152025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082F00LogY ^ 2) = (q11EdgeS004G007082F00LogY * q11EdgeS004G007082F00LogY) := pow_two q11EdgeS004G007082F00LogY
  have hBridge8 : (q11EdgeS004G007082F00LogY ^ 2) = N3.frac (539770271029972078041) (1158375778090800496152025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082F00LogH1 = N3.frac (12607162647941751194474893758065518098168177406459757492390189146458586355842700619334249572708871) (37810913135917202170803786651616550722633783877552926755373092827567836164027208368843439508203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G007082F00LogH2 = N3.frac (2176812469141920127482227994549143175951382400324905989898898207619918752) (10880439621022921119523124316225069023297718278711445131307176897595109375) := rfl
  have hInt19 : (1158375778090800496152025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10880439621022921119523124316225069023297718278711445131307176897595109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12603637711972400723601262217205516907544594625850975585124364275855945388009069456281146502734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (539770271029972078041 : Int) * (2176812469141920127482227994549143175951382400324905989898898207619918752 : Int) * (12603637711972400723601262217205516907544594625850975585124364275855945388009069456281146502734375 : Int) = (1174978656450156957877180286667063541194260202927302421941623534213655944543721017701023324832 : Int) * 1158375778090800496152025 * 10880439621022921119523124316225069023297718278711445131307176897595109375 := rfl
  have hBridge23 : ((q11EdgeS004G007082F00LogY ^ 2) * q11EdgeS004G007082F00LogH2) = N3.frac (1174978656450156957877180286667063541194260202927302421941623534213655944543721017701023324832) (12603637711972400723601262217205516907544594625850975585124364275855945388009069456281146502734375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12603637711972400723601262217205516907544594625850975585124364275855945388009069456281146502734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (37810913135917202170803786651616550722633783877552926755373092827567836164027208368843439508203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12603637711972400723601262217205516907544594625850975585124364275855945388009069456281146502734375 + (1174978656450156957877180286667063541194260202927302421941623534213655944543721017701023324832 : Int) * 3) * (37810913135917202170803786651616550722633783877552926755373092827567836164027208368843439508203125 : Int) = (12607162647941751194474893758065518098168177406459757492390189146458586355842700619334249572708871 : Int) * 3 * 12603637711972400723601262217205516907544594625850975585124364275855945388009069456281146502734375 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G007082F00LogY ^ 2) * q11EdgeS004G007082F00LogH2)) = N3.frac (12607162647941751194474893758065518098168177406459757492390189146458586355842700619334249572708871) (37810913135917202170803786651616550722633783877552926755373092827567836164027208368843439508203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (37810913135917202170803786651616550722633783877552926755373092827567836164027208368843439508203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (37810913135917202170803786651616550722633783877552926755373092827567836164027208368843439508203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12607162647941751194474893758065518098168177406459757492390189146458586355842700619334249572708871 : Int) * 37810913135917202170803786651616550722633783877552926755373092827567836164027208368843439508203125 = (12607162647941751194474893758065518098168177406459757492390189146458586355842700619334249572708871 : Int) * 37810913135917202170803786651616550722633783877552926755373092827567836164027208368843439508203125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G007082F00LogY ^ 2) * q11EdgeS004G007082F00LogH2)) = q11EdgeS004G007082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G007082F00LogY ^ 2) 1 4 q11EdgeS004G007082F00LogH2 q11EdgeS004G007082F00LogH1 q11EdgeS004G007082F00LogH2_exact hBridge32
theorem q11EdgeS004G007082F00LogH0_exact : hsum (q11EdgeS004G007082F00LogY ^ 2) 0 6 = q11EdgeS004G007082F00LogH0 := by
  have hBridge1 : q11EdgeS004G007082F00LogY = N3.frac (-23232956571) (1076278671205) := rfl
  have hInt2 : (1076278671205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1076278671205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1158375778090800496152025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-23232956571 : Int) * (-23232956571 : Int) * (1158375778090800496152025 : Int) = (539770271029972078041 : Int) * 1076278671205 * 1076278671205 := rfl
  have hBridge6 : (q11EdgeS004G007082F00LogY * q11EdgeS004G007082F00LogY) = N3.frac (539770271029972078041) (1158375778090800496152025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082F00LogY ^ 2) = (q11EdgeS004G007082F00LogY * q11EdgeS004G007082F00LogY) := pow_two q11EdgeS004G007082F00LogY
  have hBridge8 : (q11EdgeS004G007082F00LogY ^ 2) = N3.frac (539770271029972078041) (1158375778090800496152025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082F00LogH0 = N3.frac (14602016965247052313462580888974240115764038282194810215814654323895685437041546688918080047228009832178648384056655026612) (14599748641380586160296842229813803369222926427126846797493110698008214416021449847292846123577767969956837903328193359375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G007082F00LogH1 = N3.frac (12607162647941751194474893758065518098168177406459757492390189146458586355842700619334249572708871) (37810913135917202170803786651616550722633783877552926755373092827567836164027208368843439508203125) := rfl
  have hInt19 : (1158375778090800496152025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (37810913135917202170803786651616550722633783877552926755373092827567836164027208368843439508203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14599748641380586160296842229813803369222926427126846797493110698008214416021449847292846123577767969956837903328193359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (539770271029972078041 : Int) * (12607162647941751194474893758065518098168177406459757492390189146458586355842700619334249572708871 : Int) * (14599748641380586160296842229813803369222926427126846797493110698008214416021449847292846123577767969956837903328193359375 : Int) = (2268323866466153165738659160436746541111855067963418321543625887471021020096841625233923650241862221810480728461667237 : Int) * 1158375778090800496152025 * 37810913135917202170803786651616550722633783877552926755373092827567836164027208368843439508203125 := rfl
  have hBridge23 : ((q11EdgeS004G007082F00LogY ^ 2) * q11EdgeS004G007082F00LogH1) = N3.frac (2268323866466153165738659160436746541111855067963418321543625887471021020096841625233923650241862221810480728461667237) (14599748641380586160296842229813803369222926427126846797493110698008214416021449847292846123577767969956837903328193359375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14599748641380586160296842229813803369222926427126846797493110698008214416021449847292846123577767969956837903328193359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14599748641380586160296842229813803369222926427126846797493110698008214416021449847292846123577767969956837903328193359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14599748641380586160296842229813803369222926427126846797493110698008214416021449847292846123577767969956837903328193359375 + (2268323866466153165738659160436746541111855067963418321543625887471021020096841625233923650241862221810480728461667237 : Int) * 1) * (14599748641380586160296842229813803369222926427126846797493110698008214416021449847292846123577767969956837903328193359375 : Int) = (14602016965247052313462580888974240115764038282194810215814654323895685437041546688918080047228009832178648384056655026612 : Int) * 1 * 14599748641380586160296842229813803369222926427126846797493110698008214416021449847292846123577767969956837903328193359375 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G007082F00LogY ^ 2) * q11EdgeS004G007082F00LogH1)) = N3.frac (14602016965247052313462580888974240115764038282194810215814654323895685437041546688918080047228009832178648384056655026612) (14599748641380586160296842229813803369222926427126846797493110698008214416021449847292846123577767969956837903328193359375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14599748641380586160296842229813803369222926427126846797493110698008214416021449847292846123577767969956837903328193359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14599748641380586160296842229813803369222926427126846797493110698008214416021449847292846123577767969956837903328193359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14602016965247052313462580888974240115764038282194810215814654323895685437041546688918080047228009832178648384056655026612 : Int) * 14599748641380586160296842229813803369222926427126846797493110698008214416021449847292846123577767969956837903328193359375 = (14602016965247052313462580888974240115764038282194810215814654323895685437041546688918080047228009832178648384056655026612 : Int) * 14599748641380586160296842229813803369222926427126846797493110698008214416021449847292846123577767969956837903328193359375 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G007082F00LogY ^ 2) * q11EdgeS004G007082F00LogH1)) = q11EdgeS004G007082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G007082F00LogY ^ 2) 0 5 q11EdgeS004G007082F00LogH1 q11EdgeS004G007082F00LogH0 q11EdgeS004G007082F00LogH1_exact hBridge32
theorem q11EdgeS004G007082F00LogP0_exact : (q11EdgeS004G007082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G007082F00LogP0 := by
  have hBridge1 : q11EdgeS004G007082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G007082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G007082F00LogP1_exact : (q11EdgeS004G007082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G007082F00LogP1 := by
  have hBridge1 : q11EdgeS004G007082F00LogP1 = N3.frac (539770271029972078041) (1158375778090800496152025) := rfl
  have hBridge2 : q11EdgeS004G007082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G007082F00LogY = N3.frac (-23232956571) (1076278671205) := rfl
  have hInt4 : (1076278671205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1076278671205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1158375778090800496152025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-23232956571 : Int) * (-23232956571 : Int) * (1158375778090800496152025 : Int) = (539770271029972078041 : Int) * 1076278671205 * 1076278671205 := rfl
  have hBridge8 : (q11EdgeS004G007082F00LogY * q11EdgeS004G007082F00LogY) = N3.frac (539770271029972078041) (1158375778090800496152025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082F00LogY ^ 2) = (q11EdgeS004G007082F00LogY * q11EdgeS004G007082F00LogY) := pow_two q11EdgeS004G007082F00LogY
  have hBridge10 : (q11EdgeS004G007082F00LogY ^ 2) = N3.frac (539770271029972078041) (1158375778090800496152025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1158375778090800496152025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1158375778090800496152025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (539770271029972078041 : Int) * (1158375778090800496152025 : Int) = (539770271029972078041 : Int) * 1 * 1158375778090800496152025 := rfl
  have hBridge15 : (q11EdgeS004G007082F00LogP0 * (q11EdgeS004G007082F00LogY ^ 2)) = N3.frac (539770271029972078041) (1158375778090800496152025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1158375778090800496152025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1158375778090800496152025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (539770271029972078041 : Int) * 1158375778090800496152025 = (539770271029972078041 : Int) * 1158375778090800496152025 := rfl
  have hBridge19 : (q11EdgeS004G007082F00LogP0 * (q11EdgeS004G007082F00LogY ^ 2)) = q11EdgeS004G007082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082F00LogY ^ 2) 0 q11EdgeS004G007082F00LogP0 q11EdgeS004G007082F00LogP1 q11EdgeS004G007082F00LogP0_exact hBridge19
theorem q11EdgeS004G007082F00LogP2_exact : (q11EdgeS004G007082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G007082F00LogP2 := by
  have hBridge1 : q11EdgeS004G007082F00LogP2 = N3.frac (291351945487769514374145763684095794397681) (1341834443267467474754020661402353906831911600625) := rfl
  have hBridge2 : q11EdgeS004G007082F00LogP1 = N3.frac (539770271029972078041) (1158375778090800496152025) := rfl
  have hBridge3 : q11EdgeS004G007082F00LogY = N3.frac (-23232956571) (1076278671205) := rfl
  have hInt4 : (1076278671205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1076278671205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1158375778090800496152025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-23232956571 : Int) * (-23232956571 : Int) * (1158375778090800496152025 : Int) = (539770271029972078041 : Int) * 1076278671205 * 1076278671205 := rfl
  have hBridge8 : (q11EdgeS004G007082F00LogY * q11EdgeS004G007082F00LogY) = N3.frac (539770271029972078041) (1158375778090800496152025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082F00LogY ^ 2) = (q11EdgeS004G007082F00LogY * q11EdgeS004G007082F00LogY) := pow_two q11EdgeS004G007082F00LogY
  have hBridge10 : (q11EdgeS004G007082F00LogY ^ 2) = N3.frac (539770271029972078041) (1158375778090800496152025) := hBridge9.trans hBridge8
  have hInt11 : (1158375778090800496152025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1158375778090800496152025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1341834443267467474754020661402353906831911600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (539770271029972078041 : Int) * (539770271029972078041 : Int) * (1341834443267467474754020661402353906831911600625 : Int) = (291351945487769514374145763684095794397681 : Int) * 1158375778090800496152025 * 1158375778090800496152025 := rfl
  have hBridge15 : (q11EdgeS004G007082F00LogP1 * (q11EdgeS004G007082F00LogY ^ 2)) = N3.frac (291351945487769514374145763684095794397681) (1341834443267467474754020661402353906831911600625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1341834443267467474754020661402353906831911600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1341834443267467474754020661402353906831911600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (291351945487769514374145763684095794397681 : Int) * 1341834443267467474754020661402353906831911600625 = (291351945487769514374145763684095794397681 : Int) * 1341834443267467474754020661402353906831911600625 := rfl
  have hBridge19 : (q11EdgeS004G007082F00LogP1 * (q11EdgeS004G007082F00LogY ^ 2)) = q11EdgeS004G007082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082F00LogY ^ 2) 1 q11EdgeS004G007082F00LogP1 q11EdgeS004G007082F00LogP2 q11EdgeS004G007082F00LogP1_exact hBridge19
theorem q11EdgeS004G007082F00LogP3_exact : (q11EdgeS004G007082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G007082F00LogP3 := by
  have hBridge1 : q11EdgeS004G007082F00LogP3 = N3.frac (157263118581043001206827659953108913433845817961758185521422921) (1554348517288988731360446330889295574756816896958777875901025271085015625) := rfl
  have hBridge2 : q11EdgeS004G007082F00LogP2 = N3.frac (291351945487769514374145763684095794397681) (1341834443267467474754020661402353906831911600625) := rfl
  have hBridge3 : q11EdgeS004G007082F00LogY = N3.frac (-23232956571) (1076278671205) := rfl
  have hInt4 : (1076278671205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1076278671205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1158375778090800496152025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-23232956571 : Int) * (-23232956571 : Int) * (1158375778090800496152025 : Int) = (539770271029972078041 : Int) * 1076278671205 * 1076278671205 := rfl
  have hBridge8 : (q11EdgeS004G007082F00LogY * q11EdgeS004G007082F00LogY) = N3.frac (539770271029972078041) (1158375778090800496152025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082F00LogY ^ 2) = (q11EdgeS004G007082F00LogY * q11EdgeS004G007082F00LogY) := pow_two q11EdgeS004G007082F00LogY
  have hBridge10 : (q11EdgeS004G007082F00LogY ^ 2) = N3.frac (539770271029972078041) (1158375778090800496152025) := hBridge9.trans hBridge8
  have hInt11 : (1341834443267467474754020661402353906831911600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1158375778090800496152025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1554348517288988731360446330889295574756816896958777875901025271085015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (291351945487769514374145763684095794397681 : Int) * (539770271029972078041 : Int) * (1554348517288988731360446330889295574756816896958777875901025271085015625 : Int) = (157263118581043001206827659953108913433845817961758185521422921 : Int) * 1341834443267467474754020661402353906831911600625 * 1158375778090800496152025 := rfl
  have hBridge15 : (q11EdgeS004G007082F00LogP2 * (q11EdgeS004G007082F00LogY ^ 2)) = N3.frac (157263118581043001206827659953108913433845817961758185521422921) (1554348517288988731360446330889295574756816896958777875901025271085015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1554348517288988731360446330889295574756816896958777875901025271085015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1554348517288988731360446330889295574756816896958777875901025271085015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (157263118581043001206827659953108913433845817961758185521422921 : Int) * 1554348517288988731360446330889295574756816896958777875901025271085015625 = (157263118581043001206827659953108913433845817961758185521422921 : Int) * 1554348517288988731360446330889295574756816896958777875901025271085015625 := rfl
  have hBridge19 : (q11EdgeS004G007082F00LogP2 * (q11EdgeS004G007082F00LogY ^ 2)) = q11EdgeS004G007082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082F00LogY ^ 2) 2 q11EdgeS004G007082F00LogP2 q11EdgeS004G007082F00LogP3 q11EdgeS004G007082F00LogP2_exact hBridge19
theorem q11EdgeS004G007082F00LogP4_exact : (q11EdgeS004G007082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G007082F00LogP4 := by
  have hBridge1 : q11EdgeS004G007082F00LogP4 = N3.frac (84885956139508218687144751078533341302854488487446823582078022263800235065578177761) (1800519673138914389085894602457930986792084946550139369303480610836563626858438493754449500390625) := rfl
  have hBridge2 : q11EdgeS004G007082F00LogP3 = N3.frac (157263118581043001206827659953108913433845817961758185521422921) (1554348517288988731360446330889295574756816896958777875901025271085015625) := rfl
  have hBridge3 : q11EdgeS004G007082F00LogY = N3.frac (-23232956571) (1076278671205) := rfl
  have hInt4 : (1076278671205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1076278671205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1158375778090800496152025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-23232956571 : Int) * (-23232956571 : Int) * (1158375778090800496152025 : Int) = (539770271029972078041 : Int) * 1076278671205 * 1076278671205 := rfl
  have hBridge8 : (q11EdgeS004G007082F00LogY * q11EdgeS004G007082F00LogY) = N3.frac (539770271029972078041) (1158375778090800496152025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082F00LogY ^ 2) = (q11EdgeS004G007082F00LogY * q11EdgeS004G007082F00LogY) := pow_two q11EdgeS004G007082F00LogY
  have hBridge10 : (q11EdgeS004G007082F00LogY ^ 2) = N3.frac (539770271029972078041) (1158375778090800496152025) := hBridge9.trans hBridge8
  have hInt11 : (1554348517288988731360446330889295574756816896958777875901025271085015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1158375778090800496152025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1800519673138914389085894602457930986792084946550139369303480610836563626858438493754449500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (157263118581043001206827659953108913433845817961758185521422921 : Int) * (539770271029972078041 : Int) * (1800519673138914389085894602457930986792084946550139369303480610836563626858438493754449500390625 : Int) = (84885956139508218687144751078533341302854488487446823582078022263800235065578177761 : Int) * 1554348517288988731360446330889295574756816896958777875901025271085015625 * 1158375778090800496152025 := rfl
  have hBridge15 : (q11EdgeS004G007082F00LogP3 * (q11EdgeS004G007082F00LogY ^ 2)) = N3.frac (84885956139508218687144751078533341302854488487446823582078022263800235065578177761) (1800519673138914389085894602457930986792084946550139369303480610836563626858438493754449500390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1800519673138914389085894602457930986792084946550139369303480610836563626858438493754449500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1800519673138914389085894602457930986792084946550139369303480610836563626858438493754449500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (84885956139508218687144751078533341302854488487446823582078022263800235065578177761 : Int) * 1800519673138914389085894602457930986792084946550139369303480610836563626858438493754449500390625 = (84885956139508218687144751078533341302854488487446823582078022263800235065578177761 : Int) * 1800519673138914389085894602457930986792084946550139369303480610836563626858438493754449500390625 := rfl
  have hBridge19 : (q11EdgeS004G007082F00LogP3 * (q11EdgeS004G007082F00LogY ^ 2)) = q11EdgeS004G007082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082F00LogY ^ 2) 3 q11EdgeS004G007082F00LogP3 q11EdgeS004G007082F00LogP4 q11EdgeS004G007082F00LogP3_exact hBridge19
theorem q11EdgeS004G007082F00LogP5_exact : (q11EdgeS004G007082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G007082F00LogP5 := by
  have hBridge1 : q11EdgeS004G007082F00LogP5 = N3.frac (45818915552060673509485629919739480960366580549785195408000337065715088023452391916360797127639262646201) (2085678377340083737185263175687686195603275203875263828213301528286887773717349978184692303368252567136691129046884765625) := rfl
  have hBridge2 : q11EdgeS004G007082F00LogP4 = N3.frac (84885956139508218687144751078533341302854488487446823582078022263800235065578177761) (1800519673138914389085894602457930986792084946550139369303480610836563626858438493754449500390625) := rfl
  have hBridge3 : q11EdgeS004G007082F00LogY = N3.frac (-23232956571) (1076278671205) := rfl
  have hInt4 : (1076278671205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1076278671205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1158375778090800496152025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-23232956571 : Int) * (-23232956571 : Int) * (1158375778090800496152025 : Int) = (539770271029972078041 : Int) * 1076278671205 * 1076278671205 := rfl
  have hBridge8 : (q11EdgeS004G007082F00LogY * q11EdgeS004G007082F00LogY) = N3.frac (539770271029972078041) (1158375778090800496152025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082F00LogY ^ 2) = (q11EdgeS004G007082F00LogY * q11EdgeS004G007082F00LogY) := pow_two q11EdgeS004G007082F00LogY
  have hBridge10 : (q11EdgeS004G007082F00LogY ^ 2) = N3.frac (539770271029972078041) (1158375778090800496152025) := hBridge9.trans hBridge8
  have hInt11 : (1800519673138914389085894602457930986792084946550139369303480610836563626858438493754449500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1158375778090800496152025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2085678377340083737185263175687686195603275203875263828213301528286887773717349978184692303368252567136691129046884765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (84885956139508218687144751078533341302854488487446823582078022263800235065578177761 : Int) * (539770271029972078041 : Int) * (2085678377340083737185263175687686195603275203875263828213301528286887773717349978184692303368252567136691129046884765625 : Int) = (45818915552060673509485629919739480960366580549785195408000337065715088023452391916360797127639262646201 : Int) * 1800519673138914389085894602457930986792084946550139369303480610836563626858438493754449500390625 * 1158375778090800496152025 := rfl
  have hBridge15 : (q11EdgeS004G007082F00LogP4 * (q11EdgeS004G007082F00LogY ^ 2)) = N3.frac (45818915552060673509485629919739480960366580549785195408000337065715088023452391916360797127639262646201) (2085678377340083737185263175687686195603275203875263828213301528286887773717349978184692303368252567136691129046884765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2085678377340083737185263175687686195603275203875263828213301528286887773717349978184692303368252567136691129046884765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2085678377340083737185263175687686195603275203875263828213301528286887773717349978184692303368252567136691129046884765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (45818915552060673509485629919739480960366580549785195408000337065715088023452391916360797127639262646201 : Int) * 2085678377340083737185263175687686195603275203875263828213301528286887773717349978184692303368252567136691129046884765625 = (45818915552060673509485629919739480960366580549785195408000337065715088023452391916360797127639262646201 : Int) * 2085678377340083737185263175687686195603275203875263828213301528286887773717349978184692303368252567136691129046884765625 := rfl
  have hBridge19 : (q11EdgeS004G007082F00LogP4 * (q11EdgeS004G007082F00LogY ^ 2)) = q11EdgeS004G007082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082F00LogY ^ 2) 4 q11EdgeS004G007082F00LogP4 q11EdgeS004G007082F00LogP5 q11EdgeS004G007082F00LogP4_exact hBridge19
theorem q11EdgeS004G007082F00LogP6_exact : (q11EdgeS004G007082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G007082F00LogP6 := by
  have hBridge1 : q11EdgeS004G007082F00LogP6 = N3.frac (24731688465835192461337930637176812541098885732433824697370772068607398809495669504002376328127149745002663508598632544172241) (2415999313198477701123156780605055952240370775574168253584804498379676188128657838065661230228950959144209470124226989692419644116946406494140625) := rfl
  have hBridge2 : q11EdgeS004G007082F00LogP5 = N3.frac (45818915552060673509485629919739480960366580549785195408000337065715088023452391916360797127639262646201) (2085678377340083737185263175687686195603275203875263828213301528286887773717349978184692303368252567136691129046884765625) := rfl
  have hBridge3 : q11EdgeS004G007082F00LogY = N3.frac (-23232956571) (1076278671205) := rfl
  have hInt4 : (1076278671205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1076278671205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1158375778090800496152025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-23232956571 : Int) * (-23232956571 : Int) * (1158375778090800496152025 : Int) = (539770271029972078041 : Int) * 1076278671205 * 1076278671205 := rfl
  have hBridge8 : (q11EdgeS004G007082F00LogY * q11EdgeS004G007082F00LogY) = N3.frac (539770271029972078041) (1158375778090800496152025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082F00LogY ^ 2) = (q11EdgeS004G007082F00LogY * q11EdgeS004G007082F00LogY) := pow_two q11EdgeS004G007082F00LogY
  have hBridge10 : (q11EdgeS004G007082F00LogY ^ 2) = N3.frac (539770271029972078041) (1158375778090800496152025) := hBridge9.trans hBridge8
  have hInt11 : (2085678377340083737185263175687686195603275203875263828213301528286887773717349978184692303368252567136691129046884765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1158375778090800496152025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2415999313198477701123156780605055952240370775574168253584804498379676188128657838065661230228950959144209470124226989692419644116946406494140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (45818915552060673509485629919739480960366580549785195408000337065715088023452391916360797127639262646201 : Int) * (539770271029972078041 : Int) * (2415999313198477701123156780605055952240370775574168253584804498379676188128657838065661230228950959144209470124226989692419644116946406494140625 : Int) = (24731688465835192461337930637176812541098885732433824697370772068607398809495669504002376328127149745002663508598632544172241 : Int) * 2085678377340083737185263175687686195603275203875263828213301528286887773717349978184692303368252567136691129046884765625 * 1158375778090800496152025 := rfl
  have hBridge15 : (q11EdgeS004G007082F00LogP5 * (q11EdgeS004G007082F00LogY ^ 2)) = N3.frac (24731688465835192461337930637176812541098885732433824697370772068607398809495669504002376328127149745002663508598632544172241) (2415999313198477701123156780605055952240370775574168253584804498379676188128657838065661230228950959144209470124226989692419644116946406494140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2415999313198477701123156780605055952240370775574168253584804498379676188128657838065661230228950959144209470124226989692419644116946406494140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2415999313198477701123156780605055952240370775574168253584804498379676188128657838065661230228950959144209470124226989692419644116946406494140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24731688465835192461337930637176812541098885732433824697370772068607398809495669504002376328127149745002663508598632544172241 : Int) * 2415999313198477701123156780605055952240370775574168253584804498379676188128657838065661230228950959144209470124226989692419644116946406494140625 = (24731688465835192461337930637176812541098885732433824697370772068607398809495669504002376328127149745002663508598632544172241 : Int) * 2415999313198477701123156780605055952240370775574168253584804498379676188128657838065661230228950959144209470124226989692419644116946406494140625 := rfl
  have hBridge19 : (q11EdgeS004G007082F00LogP5 * (q11EdgeS004G007082F00LogY ^ 2)) = q11EdgeS004G007082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082F00LogY ^ 2) 5 q11EdgeS004G007082F00LogP5 q11EdgeS004G007082F00LogP6 q11EdgeS004G007082F00LogP5_exact hBridge19
def q11EdgeS004G007082F00LogPositive : QI := ⟨((2238893835399 : Rat) / 1099511627776), ((2238893835401 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G007082F00LogPositive_exact : logPos q11EdgeS004G007082F00LogArgument q11EdgeS004G007082F00LogK = q11EdgeS004G007082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G007082F00LogArgument q11EdgeS004G007082F00LogK q11EdgeS004G007082F00LogDown q11EdgeS004G007082F00LogUp q11EdgeS004G007082F00LogY q11EdgeS004G007082F00LogH0 q11EdgeS004G007082F00LogP6 q11EdgeS004G007082F00LogPositive
    q11EdgeS004G007082F00LogDown_exact q11EdgeS004G007082F00LogUp_exact q11EdgeS004G007082F00LogY_exact q11EdgeS004G007082F00LogH0_exact q11EdgeS004G007082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G007082F00LogDown = N3.frac (526522857317) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G007082F00LogUp = N3.frac (1053045714635) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G007082F00LogY = N3.frac (-23232956571) (1076278671205) := rfl
  have hBridge7 : q11EdgeS004G007082F00LogH0 = N3.frac (14602016965247052313462580888974240115764038282194810215814654323895685437041546688918080047228009832178648384056655026612) (14599748641380586160296842229813803369222926427126846797493110698008214416021449847292846123577767969956837903328193359375) := rfl
  have hBridge8 : q11EdgeS004G007082F00LogP6 = N3.frac (24731688465835192461337930637176812541098885732433824697370772068607398809495669504002376328127149745002663508598632544172241) (2415999313198477701123156780605055952240370775574168253584804498379676188128657838065661230228950959144209470124226989692419644116946406494140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (526522857317 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 526522857316 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G007082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1076278671205 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1076278671204 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-23232956571 : Int) * 1 < (0 : Int) * 1076278671205 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23232956570 rfl
  have hBridge16 : q11EdgeS004G007082F00LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G007082F00LogY) = N3.frac (23232956571) (1076278671205) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-23232956571) (1076278671205))
  have hInt18 : (1076278671205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (14599748641380586160296842229813803369222926427126846797493110698008214416021449847292846123577767969956837903328193359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15713398067672101349288298483461529524794403248409560937187494907194251051850291104421894592386815331184955859797646195841430029296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-23232956571 : Int) * (14602016965247052313462580888974240115764038282194810215814654323895685437041546688918080047228009832178648384056655026612 : Int) * (15713398067672101349288298483461529524794403248409560937187494907194251051850291104421894592386815331184955859797646195841430029296875 : Int) = (-339248026002589982684441220427113093347271913893813468305609001292445827293063408946302600713949981365767536220267595036805445267452 : Int) * 1076278671205 * 14599748641380586160296842229813803369222926427126846797493110698008214416021449847292846123577767969956837903328193359375 := rfl
  have hBridge22 : (q11EdgeS004G007082F00LogY * q11EdgeS004G007082F00LogH0) = N3.frac (-339248026002589982684441220427113093347271913893813468305609001292445827293063408946302600713949981365767536220267595036805445267452) (15713398067672101349288298483461529524794403248409560937187494907194251051850291104421894592386815331184955859797646195841430029296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (15713398067672101349288298483461529524794403248409560937187494907194251051850291104421894592386815331184955859797646195841430029296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15713398067672101349288298483461529524794403248409560937187494907194251051850291104421894592386815331184955859797646195841430029296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-339248026002589982684441220427113093347271913893813468305609001292445827293063408946302600713949981365767536220267595036805445267452 : Int) * (15713398067672101349288298483461529524794403248409560937187494907194251051850291104421894592386815331184955859797646195841430029296875 : Int) = (-678496052005179965368882440854226186694543827787626936611218002584891654586126817892605201427899962731535072440535190073610890534904 : Int) * 1 * 15713398067672101349288298483461529524794403248409560937187494907194251051850291104421894592386815331184955859797646195841430029296875 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G007082F00LogY * q11EdgeS004G007082F00LogH0)) = N3.frac (-678496052005179965368882440854226186694543827787626936611218002584891654586126817892605201427899962731535072440535190073610890534904) (15713398067672101349288298483461529524794403248409560937187494907194251051850291104421894592386815331184955859797646195841430029296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1076278671205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2415999313198477701123156780605055952240370775574168253584804498379676188128657838065661230228950959144209470124226989692419644116946406494140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2600288530441450198593654315884495336181942201091481078891348863295784463337291453533417936410500916228840012475480170743954646231426074003713454493408203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (23232956571 : Int) * (24731688465835192461337930637176812541098885732433824697370772068607398809495669504002376328127149745002663508598632544172241 : Int) * (2600288530441450198593654315884495336181942201091481078891348863295784463337291453533417936410500916228840012475480170743954646231426074003713454493408203125 : Int) = (574590244054250643697690739048539243815558564838126575325442365354695528990289991999056319912176515791660605574598514968740914296745611 : Int) * 1076278671205 * 2415999313198477701123156780605055952240370775574168253584804498379676188128657838065661230228950959144209470124226989692419644116946406494140625 := rfl
  have hBridge32 : ((-q11EdgeS004G007082F00LogY) * q11EdgeS004G007082F00LogP6) = N3.frac (574590244054250643697690739048539243815558564838126575325442365354695528990289991999056319912176515791660605574598514968740914296745611) (2600288530441450198593654315884495336181942201091481078891348863295784463337291453533417936410500916228840012475480170743954646231426074003713454493408203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1076278671205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1076278671205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1158375778090800496152025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-23232956571 : Int) * (-23232956571 : Int) * (1158375778090800496152025 : Int) = (539770271029972078041 : Int) * 1076278671205 * 1076278671205 := rfl
  have hBridge37 : (q11EdgeS004G007082F00LogY * q11EdgeS004G007082F00LogY) = N3.frac (539770271029972078041) (1158375778090800496152025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G007082F00LogY ^ 2) = (q11EdgeS004G007082F00LogY * q11EdgeS004G007082F00LogY) := pow_two q11EdgeS004G007082F00LogY
  have hBridge39 : (q11EdgeS004G007082F00LogY ^ 2) = N3.frac (539770271029972078041) (1158375778090800496152025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1158375778090800496152025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1158375778090800496152025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1158375778090800496152025 - (539770271029972078041 : Int) * 1) * (1158375778090800496152025 : Int) = (1157836007819770524073984 : Int) * 1 * 1158375778090800496152025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G007082F00LogY ^ 2)) = N3.frac (1157836007819770524073984) (1158375778090800496152025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2600288530441450198593654315884495336181942201091481078891348863295784463337291453533417936410500916228840012475480170743954646231426074003713454493408203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1158375778090800496152025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2599076869708051740068280261977297300597424031495564554244963425671011993417819027415455750895515720949832476491318492993908011507684505679613132800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1157836007819770524073984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (574590244054250643697690739048539243815558564838126575325442365354695528990289991999056319912176515791660605574598514968740914296745611 : Int) * 1158375778090800496152025 * (2599076869708051740068280261977297300597424031495564554244963425671011993417819027415455750895515720949832476491318492993908011507684505679613132800000000000 : Int) = (574590244054250643697690739048539243815558564838126575325442365354695528990289991999056319912176515791660605574598514968740914296745611 : Int) * 2600288530441450198593654315884495336181942201091481078891348863295784463337291453533417936410500916228840012475480170743954646231426074003713454493408203125 * (1157836007819770524073984 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G007082F00LogY) * q11EdgeS004G007082F00LogP6) / ((1 : Rat) - (q11EdgeS004G007082F00LogY ^ 2))) = N3.frac (574590244054250643697690739048539243815558564838126575325442365354695528990289991999056319912176515791660605574598514968740914296745611) (2599076869708051740068280261977297300597424031495564554244963425671011993417819027415455750895515720949832476491318492993908011507684505679613132800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2599076869708051740068280261977297300597424031495564554244963425671011993417819027415455750895515720949832476491318492993908011507684505679613132800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1299538434854025870034140130988648650298712015747782277122481712835505996708909513707727875447757860474916238245659246496954005753842252839806566400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (574590244054250643697690739048539243815558564838126575325442365354695528990289991999056319912176515791660605574598514968740914296745611 : Int) * (1299538434854025870034140130988648650298712015747782277122481712835505996708909513707727875447757860474916238245659246496954005753842252839806566400000000000 : Int) = (574590244054250643697690739048539243815558564838126575325442365354695528990289991999056319912176515791660605574598514968740914296745611 : Int) * 1 * 2599076869708051740068280261977297300597424031495564554244963425671011993417819027415455750895515720949832476491318492993908011507684505679613132800000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G007082F00LogY) * q11EdgeS004G007082F00LogP6) / ((1 : Rat) - (q11EdgeS004G007082F00LogY ^ 2)))) = N3.frac (574590244054250643697690739048539243815558564838126575325442365354695528990289991999056319912176515791660605574598514968740914296745611) (1299538434854025870034140130988648650298712015747782277122481712835505996708909513707727875447757860474916238245659246496954005753842252839806566400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS004G007082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS004G007082F00LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G007082F00LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G007082F00LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1053045714635 : Int) * 549755813888 - (526522857317 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS004G007082F00LogUp - q11EdgeS004G007082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1053045714634 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (526522857317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (1053045714634 : Int) = (1 : Int) * 1099511627776 * (526522857317 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G007082F00LogUp - q11EdgeS004G007082F00LogDown) / q11EdgeS004G007082F00LogDown) = N3.frac (1) (1053045714634) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (15713398067672101349288298483461529524794403248409560937187494907194251051850291104421894592386815331184955859797646195841430029296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1299538434854025870034140130988648650298712015747782277122481712835505996708909513707727875447757860474916238245659246496954005753842252839806566400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1819353808795636218047796183384108110418196822046895187971474397969708395392473319190819025626861004664882733543922945095735608055379153975729192960000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-678496052005179965368882440854226186694543827787626936611218002584891654586126817892605201427899962731535072440535190073610890534904 : Int) * 1299538434854025870034140130988648650298712015747782277122481712835505996708909513707727875447757860474916238245659246496954005753842252839806566400000000000 - (574590244054250643697690739048539243815558564838126575325442365354695528990289991999056319912176515791660605574598514968740914296745611 : Int) * 15713398067672101349288298483461529524794403248409560937187494907194251051850291104421894592386815331184955859797646195841430029296875) * (1819353808795636218047796183384108110418196822046895187971474397969708395392473319190819025626861004664882733543922945095735608055379153975729192960000000000 : Int) = (-78558716017515297856156487362413227248033423178406825754783040852447316146367484440589270746174799932715777362422820914058430045321587450620129329518477609 : Int) * 15713398067672101349288298483461529524794403248409560937187494907194251051850291104421894592386815331184955859797646195841430029296875 * 1299538434854025870034140130988648650298712015747782277122481712835505996708909513707727875447757860474916238245659246496954005753842252839806566400000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G007082F00LogY * q11EdgeS004G007082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G007082F00LogY) * q11EdgeS004G007082F00LogP6) / ((1 : Rat) - (q11EdgeS004G007082F00LogY ^ 2))))) = N3.frac (-78558716017515297856156487362413227248033423178406825754783040852447316146367484440589270746174799932715777362422820914058430045321587450620129329518477609) (1819353808795636218047796183384108110418196822046895187971474397969708395392473319190819025626861004664882733543922945095735608055379153975729192960000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G007082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1819353808795636218047796183384108110418196822046895187971474397969708395392473319190819025626861004664882733543922945095735608055379153975729192960000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (88835635195099424709365048016802153829013516701508554100169648338364667743773111288614210235686572493402477223824362553502715237079060252721152000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-78558716017515297856156487362413227248033423178406825754783040852447316146367484440589270746174799932715777362422820914058430045321587450620129329518477609 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 1819353808795636218047796183384108110418196822046895187971474397969708395392473319190819025626861004664882733543922945095735608055379153975729192960000000000) * (88835635195099424709365048016802153829013516701508554100169648338364667743773111288614210235686572493402477223824362553502715237079060252721152000000000000000000000 : Int) = (180892635400662300727350514478632504599920414581444537036326835804239394919043585497088972039370361478731668502351059255955642849468026318161575216540780604080112027 : Int) * 1819353808795636218047796183384108110418196822046895187971474397969708395392473319190819025626861004664882733543922945095735608055379153975729192960000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G007082F00LogY * q11EdgeS004G007082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G007082F00LogY) * q11EdgeS004G007082F00LogP6) / ((1 : Rat) - (q11EdgeS004G007082F00LogY ^ 2))))) + ((q11EdgeS004G007082F00LogK : Rat) * L2.lo)) = N3.frac (180892635400662300727350514478632504599920414581444537036326835804239394919043585497088972039370361478731668502351059255955642849468026318161575216540780604080112027) (88835635195099424709365048016802153829013516701508554100169648338364667743773111288614210235686572493402477223824362553502715237079060252721152000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (15713398067672101349288298483461529524794403248409560937187494907194251051850291104421894592386815331184955859797646195841430029296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1299538434854025870034140130988648650298712015747782277122481712835505996708909513707727875447757860474916238245659246496954005753842252839806566400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (9096769043978181090238980916920540552090984110234475939857371989848541976962366595954095128134305023324413667719614725478678040276895769878645964800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-678496052005179965368882440854226186694543827787626936611218002584891654586126817892605201427899962731535072440535190073610890534904 : Int) * 1299538434854025870034140130988648650298712015747782277122481712835505996708909513707727875447757860474916238245659246496954005753842252839806566400000000000 + (574590244054250643697690739048539243815558564838126575325442365354695528990289991999056319912176515791660605574598514968740914296745611 : Int) * 15713398067672101349288298483461529524794403248409560937187494907194251051850291104421894592386815331184955859797646195841430029296875) * (9096769043978181090238980916920540552090984110234475939857371989848541976962366595954095128134305023324413667719614725478678040276895769878645964800000000000 : Int) = (-392793580087576489272738173395306627228399445545354579360497384354502808677281229087980616325009939775592098333343633349208901748563558043538273847437949491 : Int) * 15713398067672101349288298483461529524794403248409560937187494907194251051850291104421894592386815331184955859797646195841430029296875 * 1299538434854025870034140130988648650298712015747782277122481712835505996708909513707727875447757860474916238245659246496954005753842252839806566400000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G007082F00LogY * q11EdgeS004G007082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G007082F00LogY) * q11EdgeS004G007082F00LogP6) / ((1 : Rat) - (q11EdgeS004G007082F00LogY ^ 2))))) = N3.frac (-392793580087576489272738173395306627228399445545354579360497384354502808677281229087980616325009939775592098333343633349208901748563558043538273847437949491) (9096769043978181090238980916920540552090984110234475939857371989848541976962366595954095128134305023324413667719614725478678040276895769878645964800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (9096769043978181090238980916920540552090984110234475939857371989848541976962366595954095128134305023324413667719614725478678040276895769878645964800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1053045714634 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (9096769043978181090238980916920540552090984110234475939857371989848541976962366595954095128134305023324413667719614725478678040276895769878645964800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-392793580087576489272738173395306627228399445545354579360497384354502808677281229087980616325009939775592098333343633349208901748563558043538273847437949491 : Int) * 1053045714634 + (1 : Int) * 9096769043978181090238980916920540552090984110234475939857371989848541976962366595954095128134305023324413667719614725478678040276895769878645964800000000000) * (9096769043978181090238980916920540552090984110234475939857371989848541976962366595954095128134305023324413667719614725478678040276895769878645964800000000000 : Int) = (-392793580078937957329098970816517415726069376273913890326800715139918565368920798574456059450568754718227538662427691673044491945182085636792366647437949491 : Int) * 9096769043978181090238980916920540552090984110234475939857371989848541976962366595954095128134305023324413667719614725478678040276895769878645964800000000000 * 1053045714634 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G007082F00LogY * q11EdgeS004G007082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G007082F00LogY) * q11EdgeS004G007082F00LogP6) / ((1 : Rat) - (q11EdgeS004G007082F00LogY ^ 2))))) + ((q11EdgeS004G007082F00LogUp - q11EdgeS004G007082F00LogDown) / q11EdgeS004G007082F00LogDown)) = N3.frac (-392793580078937957329098970816517415726069376273913890326800715139918565368920798574456059450568754718227538662427691673044491945182085636792366647437949491) (9096769043978181090238980916920540552090984110234475939857371989848541976962366595954095128134305023324413667719614725478678040276895769878645964800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G007082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (9096769043978181090238980916920540552090984110234475939857371989848541976962366595954095128134305023324413667719614725478678040276895769878645964800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (88835635195099424709365048016802153829013516701508554100169648338364667743773111288614210235686572493402477223824362553502715237079060252721152000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-392793580078937957329098970816517415726069376273913890326800715139918565368920798574456059450568754718227538662427691673044491945182085636792366647437949491 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 9096769043978181090238980916920540552090984110234475939857371989848541976962366595954095128134305023324413667719614725478678040276895769878645964800000000000) * (88835635195099424709365048016802153829013516701508554100169648338364667743773111288614210235686572493402477223824362553502715237079060252721152000000000000000000000 : Int) = (180892635400746661391207680231830583347818995463953148951398978787179057450122577094726041572682786720266957892332400349385534444044048738012593909128525973842181733 : Int) * 9096769043978181090238980916920540552090984110234475939857371989848541976962366595954095128134305023324413667719614725478678040276895769878645964800000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G007082F00LogY * q11EdgeS004G007082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G007082F00LogY) * q11EdgeS004G007082F00LogP6) / ((1 : Rat) - (q11EdgeS004G007082F00LogY ^ 2))))) + ((q11EdgeS004G007082F00LogUp - q11EdgeS004G007082F00LogDown) / q11EdgeS004G007082F00LogDown)) + ((q11EdgeS004G007082F00LogK : Rat) * L2.hi)) = N3.frac (180892635400746661391207680231830583347818995463953148951398978787179057450122577094726041572682786720266957892332400349385534444044048738012593909128525973842181733) (88835635195099424709365048016802153829013516701508554100169648338364667743773111288614210235686572493402477223824362553502715237079060252721152000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (88835635195099424709365048016802153829013516701508554100169648338364667743773111288614210235686572493402477223824362553502715237079060252721152000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2238893835399 : Int) * 88835635195099424709365048016802153829013516701508554100169648338364667743773111288614210235686572493402477223824362553502715237079060252721152000000000000000000000 ≤ (180892635400662300727350514478632504599920414581444537036326835804239394919043585497088972039370361478731668502351059255955642849468026318161575216540780604080112027 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10145584517649709778308321958236624043418503738726874220396908658435498382989362277022475811456383924572389365612832966629765742367410381353713877812561915204861952 rfl
  have hInt115 : (180892635400662300727350514478632504599920414581444537036326835804239394919043585497088972039370361478731668502351059255955642849468026318161575216540780604080112027 : Int) * 1099511627776 < ((2238893835399 : Int)+1) * 88835635195099424709365048016802153829013516701508554100169648338364667743773111288614210235686572493402477223824362553502715237079060252721152000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78690050677449714931056726058565529785595012962781679879772739679929169360783749011591734424230188568830087858211529586872949494711649871367438122187438084795138047 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G007082F00LogY * q11EdgeS004G007082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G007082F00LogY) * q11EdgeS004G007082F00LogP6) / ((1 : Rat) - (q11EdgeS004G007082F00LogY ^ 2))))) + ((q11EdgeS004G007082F00LogK : Rat) * L2.lo))) = N3.frac (2238893835399) 1099511627776 := root129_rdn_cert (2238893835399 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (88835635195099424709365048016802153829013516701508554100169648338364667743773111288614210235686572493402477223824362553502715237079060252721152000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2238893835401 : Int)-1) * 88835635195099424709365048016802153829013516701508554100169648338364667743773111288614210235686572493402477223824362553502715237079060252721152000000000000000000000 < (180892635400746661391207680231830583347818995463953148951398978787179057450122577094726041572682786720266957892332400349385534444044048738012593909128525973842181733 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14065480160406573129603915799235075701843480116458919764831807458849071793777408839249600062545813956776324046368276500629713935152408227587819094712834182042615807 rfl
  have hInt119 : (180892635400746661391207680231830583347818995463953148951398978787179057450122577094726041572682786720266957892332400349385534444044048738012593909128525973842181733 : Int) * 1099511627776 ≤ (2238893835401 : Int) * 88835635195099424709365048016802153829013516701508554100169648338364667743773111288614210235686572493402477223824362553502715237079060252721152000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 74770155034692851579761132217567078127170036585049634335337840879515595949995702449364610173140758536626153177456086052873001301926652025133332905287165817957384192 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G007082F00LogY * q11EdgeS004G007082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G007082F00LogY) * q11EdgeS004G007082F00LogP6) / ((1 : Rat) - (q11EdgeS004G007082F00LogY ^ 2))))) + ((q11EdgeS004G007082F00LogUp - q11EdgeS004G007082F00LogDown) / q11EdgeS004G007082F00LogDown)) + ((q11EdgeS004G007082F00LogK : Rat) * L2.hi))) = N3.frac (2238893835401) 1099511627776 := root129_rup_cert (2238893835401 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G007082F00LogPositive.lo = N3.frac (2238893835399) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G007082F00LogPositive.hi = N3.frac (2238893835401) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2238893835399 : Int) * 1099511627776 = (2238893835399 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G007082F00LogY * q11EdgeS004G007082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G007082F00LogY) * q11EdgeS004G007082F00LogP6) / ((1 : Rat) - (q11EdgeS004G007082F00LogY ^ 2))))) + ((q11EdgeS004G007082F00LogK : Rat) * L2.lo))) = q11EdgeS004G007082F00LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2238893835401 : Int) * 1099511627776 = (2238893835401 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G007082F00LogY * q11EdgeS004G007082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G007082F00LogY) * q11EdgeS004G007082F00LogP6) / ((1 : Rat) - (q11EdgeS004G007082F00LogY ^ 2))))) + ((q11EdgeS004G007082F00LogUp - q11EdgeS004G007082F00LogDown) / q11EdgeS004G007082F00LogDown)) + ((q11EdgeS004G007082F00LogK : Rat) * L2.hi))) = q11EdgeS004G007082F00LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G007082F00LogValue : QI := ⟨((2238893835399 : Rat) / 1099511627776), ((2238893835401 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G007082F00LogValue_exact : logI q11EdgeS004G007082F00LogArgument = q11EdgeS004G007082F00LogValue := by
  refine q11LogI082_exact q11EdgeS004G007082F00LogArgument q11EdgeS004G007082F00LogK q11EdgeS004G007082F00LogPositive q11EdgeS004G007082F00LogValue q11EdgeS004G007082F00LogK_exact q11EdgeS004G007082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G007082F00LogArgument = N3.frac (364124700871521337506255746442089639108281) (47523974624823898854523964213232025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (47523974624823898854523964213232025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 47523974624823898854523964213232024999999 rfl
  have hInt7 : (0 : Int) * 47523974624823898854523964213232025000000 < (364124700871521337506255746442089639108281 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 364124700871521337506255746442089639108280 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G007082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G007082F00LogPositive.lo = N3.frac (2238893835399) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G007082F00LogPositive.hi = N3.frac (2238893835401) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G007082F00LogValue.lo = N3.frac (2238893835399) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G007082F00LogValue.hi = N3.frac (2238893835401) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2238893835399 : Int) * 1099511627776 = (2238893835399 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G007082F00LogPositive.lo = q11EdgeS004G007082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2238893835401 : Int) * 1099511627776 = (2238893835401 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G007082F00LogPositive.hi = q11EdgeS004G007082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G007082F00AtanMagnitude : Rat := ((587576379641656456341 : Rat) / 137399777870000000000)
def q11EdgeS004G007082F00AtanReduced : Rat := ((137399777870000000000 : Rat) / 587576379641656456341)
def q11EdgeS004G007082F00AtanRatio : Rat := ((-37977268161656456341 : Rat) / 2487705296436625825364)
def q11EdgeS004G007082F00AtanDown : Rat := ((-4196281609 : Rat) / 274877906944)
def q11EdgeS004G007082F00AtanUp : Rat := ((-16785126435 : Rat) / 1099511627776)
def q11EdgeS004G007082F00AtanIndex : Nat := 1
theorem q11EdgeS004G007082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G007082F00AtanArgument = q11EdgeS004G007082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS004G007082F00AtanArgument = N3.frac (587576379641656456341) (137399777870000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (137399777870000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137399777869999999999 rfl
  have hInt5 : (0 : Int) * 137399777870000000000 ≤ (587576379641656456341 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 587576379641656456341 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G007082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G007082F00AtanMagnitude = N3.frac (587576379641656456341) (137399777870000000000) := rfl
  have hInt8 : (137399777870000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (137399777870000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (587576379641656456341 : Int) * 137399777870000000000 = (587576379641656456341 : Int) * 137399777870000000000 := rfl
  have hBridge11 : q11EdgeS004G007082F00AtanArgument = q11EdgeS004G007082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G007082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS004G007082F00AtanMagnitude = q11EdgeS004G007082F00AtanReduced := by
  have hBridge1 : q11EdgeS004G007082F00AtanMagnitude = N3.frac (587576379641656456341) (137399777870000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (137399777870000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137399777869999999999 rfl
  have hInt5 : (1 : Int) * 137399777870000000000 < (587576379641656456341 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 450176601771656456340 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G007082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137399777870000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (587576379641656456341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (587576379641656456341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 137399777870000000000 * (587576379641656456341 : Int) = (137399777870000000000 : Int) * 1 * (587576379641656456341 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G007082F00AtanMagnitude) = N3.frac (137399777870000000000) (587576379641656456341) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G007082F00AtanReduced = N3.frac (137399777870000000000) (587576379641656456341) := rfl
  have hInt14 : (587576379641656456341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (587576379641656456341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (137399777870000000000 : Int) * 587576379641656456341 = (137399777870000000000 : Int) * 587576379641656456341 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G007082F00AtanMagnitude) = q11EdgeS004G007082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G007082F00AtanIndex_exact : atIdx q11EdgeS004G007082F00AtanReduced = q11EdgeS004G007082F00AtanIndex := by
  have hBridge1 : q11EdgeS004G007082F00AtanReduced = N3.frac (137399777870000000000) (587576379641656456341) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (587576379641656456341 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 587576379641656456340 rfl
  have hInt12 : (1 : Int) * 587576379641656456341 ≤ (137399777870000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 511621843318343543659 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G007082F00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (587576379641656456341 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 587576379641656456340 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (137399777870000000000 : Int) * 8 < (3 : Int) * 587576379641656456341 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 663530915964969369022 rfl
  have hBridge25 : q11EdgeS004G007082F00AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G007082F00AtanIndex]
theorem q11EdgeS004G007082F00AtanRatio_exact : (q11EdgeS004G007082F00AtanReduced - (q11EdgeS004G007082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS004G007082F00AtanReduced * ((q11EdgeS004G007082F00AtanIndex : Rat) / 4)) = q11EdgeS004G007082F00AtanRatio := by
  have hBridge1 : q11EdgeS004G007082F00AtanReduced = N3.frac (137399777870000000000) (587576379641656456341) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G007082F00AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G007082F00AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G007082F00AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G007082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (587576379641656456341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2350305518566625825364 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((137399777870000000000 : Int) * 4 - (1 : Int) * 587576379641656456341) * (2350305518566625825364 : Int) = (-37977268161656456341 : Int) * 587576379641656456341 * 4 := rfl
  have hBridge16 : (q11EdgeS004G007082F00AtanReduced - ((q11EdgeS004G007082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (-37977268161656456341) (2350305518566625825364) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (587576379641656456341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (587576379641656456341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (137399777870000000000 : Int) * (1 : Int) * (587576379641656456341 : Int) = (34349944467500000000 : Int) * 587576379641656456341 * 4 := rfl
  have hBridge22 : (q11EdgeS004G007082F00AtanReduced * ((q11EdgeS004G007082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (34349944467500000000) (587576379641656456341) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (587576379641656456341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (587576379641656456341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 587576379641656456341 + (34349944467500000000 : Int) * 1) * (587576379641656456341 : Int) = (621926324109156456341 : Int) * 1 * 587576379641656456341 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G007082F00AtanReduced * ((q11EdgeS004G007082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (621926324109156456341) (587576379641656456341) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2350305518566625825364 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (587576379641656456341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2487705296436625825364 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (621926324109156456341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-37977268161656456341 : Int) * 587576379641656456341 * (2487705296436625825364 : Int) = (-37977268161656456341 : Int) * 2350305518566625825364 * (621926324109156456341 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G007082F00AtanReduced - ((q11EdgeS004G007082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G007082F00AtanReduced * ((q11EdgeS004G007082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-37977268161656456341) (2487705296436625825364) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G007082F00AtanRatio = N3.frac (-37977268161656456341) (2487705296436625825364) := rfl
  have hInt35 : (2487705296436625825364 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2487705296436625825364 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-37977268161656456341 : Int) * 2487705296436625825364 = (-37977268161656456341 : Int) * 2487705296436625825364 := rfl
  have hBridge38 : ((q11EdgeS004G007082F00AtanReduced - ((q11EdgeS004G007082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G007082F00AtanReduced * ((q11EdgeS004G007082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G007082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G007082F00AtanDown_exact : rdn q11EdgeS004G007082F00AtanRatio = q11EdgeS004G007082F00AtanDown := by
  have hBridge1 : q11EdgeS004G007082F00AtanRatio = N3.frac (-37977268161656456341) (2487705296436625825364) := rfl
  have hInt2 : 0 < (2487705296436625825364 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-16785126436 : Int) * 2487705296436625825364 ≤ (-37977268161656456341 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1287075319964808795088 rfl
  have hInt4 : (-37977268161656456341 : Int) * 1099511627776 < ((-16785126436 : Int)+1) * 2487705296436625825364 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1200629976471817030275 rfl
  have hBridge5 : (rdn q11EdgeS004G007082F00AtanRatio) = N3.frac (-16785126436) 1099511627776 := root129_rdn_cert (-16785126436 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G007082F00AtanDown = N3.frac (-4196281609) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-16785126436 : Int) * 274877906944 = (-4196281609 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G007082F00AtanRatio) = q11EdgeS004G007082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G007082F00AtanUp_exact : rup q11EdgeS004G007082F00AtanRatio = q11EdgeS004G007082F00AtanUp := by
  have hBridge1 : q11EdgeS004G007082F00AtanRatio = N3.frac (-37977268161656456341) (2487705296436625825364) := rfl
  have hInt2 : 0 < (2487705296436625825364 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-16785126435 : Int)-1) * 2487705296436625825364 < (-37977268161656456341 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1287075319964808795087 rfl
  have hInt4 : (-37977268161656456341 : Int) * 1099511627776 ≤ (-16785126435 : Int) * 2487705296436625825364 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1200629976471817030276 rfl
  have hBridge5 : (rup q11EdgeS004G007082F00AtanRatio) = N3.frac (-16785126435) 1099511627776 := root129_rup_cert (-16785126435 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G007082F00AtanUp = N3.frac (-16785126435) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-16785126435 : Int) * 1099511627776 = (-16785126435 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G007082F00AtanRatio) = q11EdgeS004G007082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G007082F00AtanH0 : Rat := ((8532334187210285206268080898665149514601254364526726747146083911094289438381058069457206655761731371557623087881793173 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS004G007082F00AtanH1 : Rat := ((37639161893076986717474147303965034312996711328095202826035366849895257349901369173406480864507 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS004G007082F00AtanH2 : Rat := ((298882136125907020819118952311052862221566697245695453033970277373858933 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS004G007082F00AtanH3 : Rat := ((565087658751171358705131155288540422269549984415 : Rat) / (693 * 2 ^ 152))
def q11EdgeS004G007082F00AtanH4 : Rat := ((830978021970979272950567 : Rat) / (99 * 2 ^ 76))
def q11EdgeS004G007082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G007082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G007082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G007082F00AtanP1 : Rat := ((17608779342031628881 : Rat) / (1 * 2 ^ 76))
def q11EdgeS004G007082F00AtanP2 : Rat := ((310069109916359844936727752990113312161 : Rat) / (1 * 2 ^ 152))
def q11EdgeS004G007082F00AtanP3 : Rat := ((5459938537297331724339495419419068236048535866188856121841 : Rat) / (1 * 2 ^ 228))
def q11EdgeS004G007082F00AtanP4 : Rat := ((96142852924323643125534036902896773100040688868261265000019955062425830489921 : Rat) / (1 * 2 ^ 304))
def q11EdgeS004G007082F00AtanP5 : Rat := ((1692958282457815347245227996247498342237109112094553510634511274518607380494409458175873883008401 : Rat) / (1 * 2 ^ 380))
def q11EdgeS004G007082F00AtanP6 : Rat := ((29810928831064526249076149977540995322075233570464851006665013736745335827853598378740120431833575533368822637229281 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS004G007082F00AtanH6_exact : hsum (-q11EdgeS004G007082F00AtanDown ^ 2) 6 0 = q11EdgeS004G007082F00AtanH6 := by
  have hBridge1 : q11EdgeS004G007082F00AtanDown = N3.frac (-4196281609) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-4196281609 : Int) * (-4196281609 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (17608779342031628881 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G007082F00AtanDown * q11EdgeS004G007082F00AtanDown) = N3.frac (17608779342031628881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082F00AtanDown ^ 2) = (q11EdgeS004G007082F00AtanDown * q11EdgeS004G007082F00AtanDown) := pow_two q11EdgeS004G007082F00AtanDown
  have hBridge8 : (q11EdgeS004G007082F00AtanDown ^ 2) = N3.frac (17608779342031628881) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G007082F00AtanDown ^ 2)) = N3.frac (-17608779342031628881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17608779342031628881) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G007082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G007082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G007082F00AtanH5_exact : hsum (-q11EdgeS004G007082F00AtanDown ^ 2) 5 1 = q11EdgeS004G007082F00AtanH5 := by
  have hBridge1 : q11EdgeS004G007082F00AtanDown = N3.frac (-4196281609) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-4196281609 : Int) * (-4196281609 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (17608779342031628881 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G007082F00AtanDown * q11EdgeS004G007082F00AtanDown) = N3.frac (17608779342031628881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082F00AtanDown ^ 2) = (q11EdgeS004G007082F00AtanDown * q11EdgeS004G007082F00AtanDown) := pow_two q11EdgeS004G007082F00AtanDown
  have hBridge8 : (q11EdgeS004G007082F00AtanDown ^ 2) = N3.frac (17608779342031628881) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G007082F00AtanDown ^ 2)) = N3.frac (-17608779342031628881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17608779342031628881) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G007082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G007082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-17608779342031628881 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G007082F00AtanDown ^ 2)) * q11EdgeS004G007082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G007082F00AtanDown ^ 2)) * q11EdgeS004G007082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G007082F00AtanDown ^ 2)) * q11EdgeS004G007082F00AtanH6)) = q11EdgeS004G007082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G007082F00AtanDown ^ 2) 5 0 q11EdgeS004G007082F00AtanH6 q11EdgeS004G007082F00AtanH5 q11EdgeS004G007082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_efc65fba28c5ff04 : q11EdgeS004G007082F00AtanH4 = N3.frac (830978021970979272950567) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G007082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082F00AtanH4_exact : hsum (-q11EdgeS004G007082F00AtanDown ^ 2) 4 2 = q11EdgeS004G007082F00AtanH4 := by
  have hBridge1 : q11EdgeS004G007082F00AtanDown = N3.frac (-4196281609) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-4196281609 : Int) * (-4196281609 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (17608779342031628881 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G007082F00AtanDown * q11EdgeS004G007082F00AtanDown) = N3.frac (17608779342031628881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082F00AtanDown ^ 2) = (q11EdgeS004G007082F00AtanDown * q11EdgeS004G007082F00AtanDown) := pow_two q11EdgeS004G007082F00AtanDown
  have hBridge8 : (q11EdgeS004G007082F00AtanDown ^ 2) = N3.frac (17608779342031628881) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G007082F00AtanDown ^ 2)) = N3.frac (-17608779342031628881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17608779342031628881) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G007082F00AtanH4 = N3.frac (830978021970979272950567) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_efc65fba28c5ff04
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G007082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-17608779342031628881 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-17608779342031628881 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G007082F00AtanDown ^ 2)) * q11EdgeS004G007082F00AtanH5) = N3.frac (-17608779342031628881) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-17608779342031628881 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (830978021970979272950567 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G007082F00AtanDown ^ 2)) * q11EdgeS004G007082F00AtanH5)) = N3.frac (830978021970979272950567) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (830978021970979272950567 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (830978021970979272950567 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G007082F00AtanDown ^ 2)) * q11EdgeS004G007082F00AtanH5)) = q11EdgeS004G007082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G007082F00AtanDown ^ 2) 4 1 q11EdgeS004G007082F00AtanH5 q11EdgeS004G007082F00AtanH4 q11EdgeS004G007082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2ba97f4faa147b04 : q11EdgeS004G007082F00AtanH3 = N3.frac (565087658751171358705131155288540422269549984415) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G007082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082F00AtanH3_exact : hsum (-q11EdgeS004G007082F00AtanDown ^ 2) 3 3 = q11EdgeS004G007082F00AtanH3 := by
  have hBridge1 : q11EdgeS004G007082F00AtanDown = N3.frac (-4196281609) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-4196281609 : Int) * (-4196281609 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (17608779342031628881 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G007082F00AtanDown * q11EdgeS004G007082F00AtanDown) = N3.frac (17608779342031628881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082F00AtanDown ^ 2) = (q11EdgeS004G007082F00AtanDown * q11EdgeS004G007082F00AtanDown) := pow_two q11EdgeS004G007082F00AtanDown
  have hBridge8 : (q11EdgeS004G007082F00AtanDown ^ 2) = N3.frac (17608779342031628881) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G007082F00AtanDown ^ 2)) = N3.frac (-17608779342031628881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17608779342031628881) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G007082F00AtanH3 = N3.frac (565087658751171358705131155288540422269549984415) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_2ba97f4faa147b04
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G007082F00AtanH4 = N3.frac (830978021970979272950567) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_efc65fba28c5ff04
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-17608779342031628881 : Int) * (830978021970979272950567 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-14632508626964884850012659065664534002525527 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G007082F00AtanDown ^ 2)) * q11EdgeS004G007082F00AtanH4) = N3.frac (-14632508626964884850012659065664534002525527) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-14632508626964884850012659065664534002525527 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (565087658751171358705131155288540422269549984415 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G007082F00AtanDown ^ 2)) * q11EdgeS004G007082F00AtanH4)) = N3.frac (565087658751171358705131155288540422269549984415) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (565087658751171358705131155288540422269549984415 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (565087658751171358705131155288540422269549984415 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G007082F00AtanDown ^ 2)) * q11EdgeS004G007082F00AtanH4)) = q11EdgeS004G007082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G007082F00AtanDown ^ 2) 3 2 q11EdgeS004G007082F00AtanH4 q11EdgeS004G007082F00AtanH3 q11EdgeS004G007082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_da7a64e95a536593 : q11EdgeS004G007082F00AtanH2 = N3.frac (298882136125907020819118952311052862221566697245695453033970277373858933) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G007082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082F00AtanH2_exact : hsum (-q11EdgeS004G007082F00AtanDown ^ 2) 2 4 = q11EdgeS004G007082F00AtanH2 := by
  have hBridge1 : q11EdgeS004G007082F00AtanDown = N3.frac (-4196281609) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-4196281609 : Int) * (-4196281609 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (17608779342031628881 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G007082F00AtanDown * q11EdgeS004G007082F00AtanDown) = N3.frac (17608779342031628881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082F00AtanDown ^ 2) = (q11EdgeS004G007082F00AtanDown * q11EdgeS004G007082F00AtanDown) := pow_two q11EdgeS004G007082F00AtanDown
  have hBridge8 : (q11EdgeS004G007082F00AtanDown ^ 2) = N3.frac (17608779342031628881) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G007082F00AtanDown ^ 2)) = N3.frac (-17608779342031628881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17608779342031628881) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G007082F00AtanH2 = N3.frac (298882136125907020819118952311052862221566697245695453033970277373858933) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_da7a64e95a536593
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G007082F00AtanH3 = N3.frac (565087658751171358705131155288540422269549984415) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_2ba97f4faa147b04
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-17608779342031628881 : Int) * (565087658751171358705131155288540422269549984415 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-9950503891854644829782194764160537544392022286882927301310613889615 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G007082F00AtanDown ^ 2)) * q11EdgeS004G007082F00AtanH3) = N3.frac (-9950503891854644829782194764160537544392022286882927301310613889615) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-9950503891854644829782194764160537544392022286882927301310613889615 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298882136125907020819118952311052862221566697245695453033970277373858933 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G007082F00AtanDown ^ 2)) * q11EdgeS004G007082F00AtanH3)) = N3.frac (298882136125907020819118952311052862221566697245695453033970277373858933) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298882136125907020819118952311052862221566697245695453033970277373858933 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298882136125907020819118952311052862221566697245695453033970277373858933 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G007082F00AtanDown ^ 2)) * q11EdgeS004G007082F00AtanH3)) = q11EdgeS004G007082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G007082F00AtanDown ^ 2) 2 3 q11EdgeS004G007082F00AtanH3 q11EdgeS004G007082F00AtanH2 q11EdgeS004G007082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_8a9f7962a1f63a4a : q11EdgeS004G007082F00AtanH1 = N3.frac (37639161893076986717474147303965034312996711328095202826035366849895257349901369173406480864507) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G007082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082F00AtanH1_exact : hsum (-q11EdgeS004G007082F00AtanDown ^ 2) 1 5 = q11EdgeS004G007082F00AtanH1 := by
  have hBridge1 : q11EdgeS004G007082F00AtanDown = N3.frac (-4196281609) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-4196281609 : Int) * (-4196281609 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (17608779342031628881 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G007082F00AtanDown * q11EdgeS004G007082F00AtanDown) = N3.frac (17608779342031628881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082F00AtanDown ^ 2) = (q11EdgeS004G007082F00AtanDown * q11EdgeS004G007082F00AtanDown) := pow_two q11EdgeS004G007082F00AtanDown
  have hBridge8 : (q11EdgeS004G007082F00AtanDown ^ 2) = N3.frac (17608779342031628881) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G007082F00AtanDown ^ 2)) = N3.frac (-17608779342031628881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17608779342031628881) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G007082F00AtanH1 = N3.frac (37639161893076986717474147303965034312996711328095202826035366849895257349901369173406480864507) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_8a9f7962a1f63a4a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G007082F00AtanH2 = N3.frac (298882136125907020819118952311052862221566697245695453033970277373858933) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_da7a64e95a536593
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-17608779342031628881 : Int) * (298882136125907020819118952311052862221566697245695453033970277373858933 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-5262949584316156766729017840274103234424586851299085720508654173709069725093156862702643973 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G007082F00AtanDown ^ 2)) * q11EdgeS004G007082F00AtanH2) = N3.frac (-5262949584316156766729017840274103234424586851299085720508654173709069725093156862702643973) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-5262949584316156766729017840274103234424586851299085720508654173709069725093156862702643973 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37639161893076986717474147303965034312996711328095202826035366849895257349901369173406480864507 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G007082F00AtanDown ^ 2)) * q11EdgeS004G007082F00AtanH2)) = N3.frac (37639161893076986717474147303965034312996711328095202826035366849895257349901369173406480864507) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37639161893076986717474147303965034312996711328095202826035366849895257349901369173406480864507 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37639161893076986717474147303965034312996711328095202826035366849895257349901369173406480864507 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G007082F00AtanDown ^ 2)) * q11EdgeS004G007082F00AtanH2)) = q11EdgeS004G007082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G007082F00AtanDown ^ 2) 1 4 q11EdgeS004G007082F00AtanH2 q11EdgeS004G007082F00AtanH1 q11EdgeS004G007082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_87612df52e901615 : q11EdgeS004G007082F00AtanH0 = N3.frac (8532334187210285206268080898665149514601254364526726747146083911094289438381058069457206655761731371557623087881793173) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G007082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082F00AtanH0_exact : hsum (-q11EdgeS004G007082F00AtanDown ^ 2) 0 6 = q11EdgeS004G007082F00AtanH0 := by
  have hBridge1 : q11EdgeS004G007082F00AtanDown = N3.frac (-4196281609) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-4196281609 : Int) * (-4196281609 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (17608779342031628881 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G007082F00AtanDown * q11EdgeS004G007082F00AtanDown) = N3.frac (17608779342031628881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082F00AtanDown ^ 2) = (q11EdgeS004G007082F00AtanDown * q11EdgeS004G007082F00AtanDown) := pow_two q11EdgeS004G007082F00AtanDown
  have hBridge8 : (q11EdgeS004G007082F00AtanDown ^ 2) = N3.frac (17608779342031628881) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G007082F00AtanDown ^ 2)) = N3.frac (-17608779342031628881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17608779342031628881) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G007082F00AtanH0 = N3.frac (8532334187210285206268080898665149514601254364526726747146083911094289438381058069457206655761731371557623087881793173) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_87612df52e901615
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G007082F00AtanH1 = N3.frac (37639161893076986717474147303965034312996711328095202826035366849895257349901369173406480864507) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_8a9f7962a1f63a4a
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-17608779342031628881 : Int) * (37639161893076986717474147303965034312996711328095202826035366849895257349901369173406480864507 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-662779696394198141098723022201850061326671233446546881468379262674682758806603577195380061783171904562286269026667 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G007082F00AtanDown ^ 2)) * q11EdgeS004G007082F00AtanH1) = N3.frac (-662779696394198141098723022201850061326671233446546881468379262674682758806603577195380061783171904562286269026667) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-662779696394198141098723022201850061326671233446546881468379262674682758806603577195380061783171904562286269026667 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8532334187210285206268080898665149514601254364526726747146083911094289438381058069457206655761731371557623087881793173 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G007082F00AtanDown ^ 2)) * q11EdgeS004G007082F00AtanH1)) = N3.frac (8532334187210285206268080898665149514601254364526726747146083911094289438381058069457206655761731371557623087881793173) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8532334187210285206268080898665149514601254364526726747146083911094289438381058069457206655761731371557623087881793173 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8532334187210285206268080898665149514601254364526726747146083911094289438381058069457206655761731371557623087881793173 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G007082F00AtanDown ^ 2)) * q11EdgeS004G007082F00AtanH1)) = q11EdgeS004G007082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G007082F00AtanDown ^ 2) 0 5 q11EdgeS004G007082F00AtanH1 q11EdgeS004G007082F00AtanH0 q11EdgeS004G007082F00AtanH1_exact hBridge33
theorem q11EdgeS004G007082F00AtanP0_exact : (q11EdgeS004G007082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G007082F00AtanP0 := by
  have hBridge1 : q11EdgeS004G007082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G007082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_15df49438edab107 : q11EdgeS004G007082F00AtanP1 = N3.frac (17608779342031628881) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G007082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082F00AtanP1_exact : (q11EdgeS004G007082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G007082F00AtanP1 := by
  have hBridge1 : q11EdgeS004G007082F00AtanP1 = N3.frac (17608779342031628881) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_15df49438edab107
  have hBridge2 : q11EdgeS004G007082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G007082F00AtanDown = N3.frac (-4196281609) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-4196281609 : Int) * (-4196281609 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (17608779342031628881 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G007082F00AtanDown * q11EdgeS004G007082F00AtanDown) = N3.frac (17608779342031628881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082F00AtanDown ^ 2) = (q11EdgeS004G007082F00AtanDown * q11EdgeS004G007082F00AtanDown) := pow_two q11EdgeS004G007082F00AtanDown
  have hBridge10 : (q11EdgeS004G007082F00AtanDown ^ 2) = N3.frac (17608779342031628881) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (17608779342031628881 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (17608779342031628881 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G007082F00AtanP0 * (q11EdgeS004G007082F00AtanDown ^ 2)) = N3.frac (17608779342031628881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17608779342031628881 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (17608779342031628881 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G007082F00AtanP0 * (q11EdgeS004G007082F00AtanDown ^ 2)) = q11EdgeS004G007082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082F00AtanDown ^ 2) 0 q11EdgeS004G007082F00AtanP0 q11EdgeS004G007082F00AtanP1 q11EdgeS004G007082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_cb73124bc05b5bd4 : q11EdgeS004G007082F00AtanP2 = N3.frac (310069109916359844936727752990113312161) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G007082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082F00AtanP2_exact : (q11EdgeS004G007082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G007082F00AtanP2 := by
  have hBridge1 : q11EdgeS004G007082F00AtanP2 = N3.frac (310069109916359844936727752990113312161) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_cb73124bc05b5bd4
  have hBridge2 : q11EdgeS004G007082F00AtanP1 = N3.frac (17608779342031628881) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_15df49438edab107
  have hBridge3 : q11EdgeS004G007082F00AtanDown = N3.frac (-4196281609) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-4196281609 : Int) * (-4196281609 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (17608779342031628881 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G007082F00AtanDown * q11EdgeS004G007082F00AtanDown) = N3.frac (17608779342031628881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082F00AtanDown ^ 2) = (q11EdgeS004G007082F00AtanDown * q11EdgeS004G007082F00AtanDown) := pow_two q11EdgeS004G007082F00AtanDown
  have hBridge10 : (q11EdgeS004G007082F00AtanDown ^ 2) = N3.frac (17608779342031628881) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17608779342031628881 : Int) * (17608779342031628881 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (310069109916359844936727752990113312161 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G007082F00AtanP1 * (q11EdgeS004G007082F00AtanDown ^ 2)) = N3.frac (310069109916359844936727752990113312161) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (310069109916359844936727752990113312161 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (310069109916359844936727752990113312161 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G007082F00AtanP1 * (q11EdgeS004G007082F00AtanDown ^ 2)) = q11EdgeS004G007082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082F00AtanDown ^ 2) 1 q11EdgeS004G007082F00AtanP1 q11EdgeS004G007082F00AtanP2 q11EdgeS004G007082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_3667a6d48b05924a : q11EdgeS004G007082F00AtanP3 = N3.frac (5459938537297331724339495419419068236048535866188856121841) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G007082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082F00AtanP3_exact : (q11EdgeS004G007082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G007082F00AtanP3 := by
  have hBridge1 : q11EdgeS004G007082F00AtanP3 = N3.frac (5459938537297331724339495419419068236048535866188856121841) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_3667a6d48b05924a
  have hBridge2 : q11EdgeS004G007082F00AtanP2 = N3.frac (310069109916359844936727752990113312161) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_cb73124bc05b5bd4
  have hBridge3 : q11EdgeS004G007082F00AtanDown = N3.frac (-4196281609) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-4196281609 : Int) * (-4196281609 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (17608779342031628881 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G007082F00AtanDown * q11EdgeS004G007082F00AtanDown) = N3.frac (17608779342031628881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082F00AtanDown ^ 2) = (q11EdgeS004G007082F00AtanDown * q11EdgeS004G007082F00AtanDown) := pow_two q11EdgeS004G007082F00AtanDown
  have hBridge10 : (q11EdgeS004G007082F00AtanDown ^ 2) = N3.frac (17608779342031628881) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (310069109916359844936727752990113312161 : Int) * (17608779342031628881 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (5459938537297331724339495419419068236048535866188856121841 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G007082F00AtanP2 * (q11EdgeS004G007082F00AtanDown ^ 2)) = N3.frac (5459938537297331724339495419419068236048535866188856121841) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5459938537297331724339495419419068236048535866188856121841 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (5459938537297331724339495419419068236048535866188856121841 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G007082F00AtanP2 * (q11EdgeS004G007082F00AtanDown ^ 2)) = q11EdgeS004G007082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082F00AtanDown ^ 2) 2 q11EdgeS004G007082F00AtanP2 q11EdgeS004G007082F00AtanP3 q11EdgeS004G007082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_3677d1cc17b2cd57 : q11EdgeS004G007082F00AtanP4 = N3.frac (96142852924323643125534036902896773100040688868261265000019955062425830489921) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G007082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082F00AtanP4_exact : (q11EdgeS004G007082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G007082F00AtanP4 := by
  have hBridge1 : q11EdgeS004G007082F00AtanP4 = N3.frac (96142852924323643125534036902896773100040688868261265000019955062425830489921) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_3677d1cc17b2cd57
  have hBridge2 : q11EdgeS004G007082F00AtanP3 = N3.frac (5459938537297331724339495419419068236048535866188856121841) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_3667a6d48b05924a
  have hBridge3 : q11EdgeS004G007082F00AtanDown = N3.frac (-4196281609) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-4196281609 : Int) * (-4196281609 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (17608779342031628881 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G007082F00AtanDown * q11EdgeS004G007082F00AtanDown) = N3.frac (17608779342031628881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082F00AtanDown ^ 2) = (q11EdgeS004G007082F00AtanDown * q11EdgeS004G007082F00AtanDown) := pow_two q11EdgeS004G007082F00AtanDown
  have hBridge10 : (q11EdgeS004G007082F00AtanDown ^ 2) = N3.frac (17608779342031628881) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5459938537297331724339495419419068236048535866188856121841 : Int) * (17608779342031628881 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (96142852924323643125534036902896773100040688868261265000019955062425830489921 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G007082F00AtanP3 * (q11EdgeS004G007082F00AtanDown ^ 2)) = N3.frac (96142852924323643125534036902896773100040688868261265000019955062425830489921) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (96142852924323643125534036902896773100040688868261265000019955062425830489921 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (96142852924323643125534036902896773100040688868261265000019955062425830489921 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G007082F00AtanP3 * (q11EdgeS004G007082F00AtanDown ^ 2)) = q11EdgeS004G007082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082F00AtanDown ^ 2) 3 q11EdgeS004G007082F00AtanP3 q11EdgeS004G007082F00AtanP4 q11EdgeS004G007082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_6f0aa07e14c25a1f : q11EdgeS004G007082F00AtanP5 = N3.frac (1692958282457815347245227996247498342237109112094553510634511274518607380494409458175873883008401) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G007082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082F00AtanP5_exact : (q11EdgeS004G007082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G007082F00AtanP5 := by
  have hBridge1 : q11EdgeS004G007082F00AtanP5 = N3.frac (1692958282457815347245227996247498342237109112094553510634511274518607380494409458175873883008401) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_6f0aa07e14c25a1f
  have hBridge2 : q11EdgeS004G007082F00AtanP4 = N3.frac (96142852924323643125534036902896773100040688868261265000019955062425830489921) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_3677d1cc17b2cd57
  have hBridge3 : q11EdgeS004G007082F00AtanDown = N3.frac (-4196281609) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-4196281609 : Int) * (-4196281609 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (17608779342031628881 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G007082F00AtanDown * q11EdgeS004G007082F00AtanDown) = N3.frac (17608779342031628881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082F00AtanDown ^ 2) = (q11EdgeS004G007082F00AtanDown * q11EdgeS004G007082F00AtanDown) := pow_two q11EdgeS004G007082F00AtanDown
  have hBridge10 : (q11EdgeS004G007082F00AtanDown ^ 2) = N3.frac (17608779342031628881) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (96142852924323643125534036902896773100040688868261265000019955062425830489921 : Int) * (17608779342031628881 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (1692958282457815347245227996247498342237109112094553510634511274518607380494409458175873883008401 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G007082F00AtanP4 * (q11EdgeS004G007082F00AtanDown ^ 2)) = N3.frac (1692958282457815347245227996247498342237109112094553510634511274518607380494409458175873883008401) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1692958282457815347245227996247498342237109112094553510634511274518607380494409458175873883008401 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (1692958282457815347245227996247498342237109112094553510634511274518607380494409458175873883008401 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G007082F00AtanP4 * (q11EdgeS004G007082F00AtanDown ^ 2)) = q11EdgeS004G007082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082F00AtanDown ^ 2) 4 q11EdgeS004G007082F00AtanP4 q11EdgeS004G007082F00AtanP5 q11EdgeS004G007082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_5b9de004dc53cba0 : q11EdgeS004G007082F00AtanP6 = N3.frac (29810928831064526249076149977540995322075233570464851006665013736745335827853598378740120431833575533368822637229281) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS004G007082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082F00AtanP6_exact : (q11EdgeS004G007082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G007082F00AtanP6 := by
  have hBridge1 : q11EdgeS004G007082F00AtanP6 = N3.frac (29810928831064526249076149977540995322075233570464851006665013736745335827853598378740120431833575533368822637229281) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_5b9de004dc53cba0
  have hBridge2 : q11EdgeS004G007082F00AtanP5 = N3.frac (1692958282457815347245227996247498342237109112094553510634511274518607380494409458175873883008401) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_6f0aa07e14c25a1f
  have hBridge3 : q11EdgeS004G007082F00AtanDown = N3.frac (-4196281609) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-4196281609 : Int) * (-4196281609 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (17608779342031628881 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G007082F00AtanDown * q11EdgeS004G007082F00AtanDown) = N3.frac (17608779342031628881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082F00AtanDown ^ 2) = (q11EdgeS004G007082F00AtanDown * q11EdgeS004G007082F00AtanDown) := pow_two q11EdgeS004G007082F00AtanDown
  have hBridge10 : (q11EdgeS004G007082F00AtanDown ^ 2) = N3.frac (17608779342031628881) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1692958282457815347245227996247498342237109112094553510634511274518607380494409458175873883008401 : Int) * (17608779342031628881 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (29810928831064526249076149977540995322075233570464851006665013736745335827853598378740120431833575533368822637229281 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G007082F00AtanP5 * (q11EdgeS004G007082F00AtanDown ^ 2)) = N3.frac (29810928831064526249076149977540995322075233570464851006665013736745335827853598378740120431833575533368822637229281) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (29810928831064526249076149977540995322075233570464851006665013736745335827853598378740120431833575533368822637229281 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (29810928831064526249076149977540995322075233570464851006665013736745335827853598378740120431833575533368822637229281 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G007082F00AtanP5 * (q11EdgeS004G007082F00AtanDown ^ 2)) = q11EdgeS004G007082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082F00AtanDown ^ 2) 5 q11EdgeS004G007082F00AtanP5 q11EdgeS004G007082F00AtanP6 q11EdgeS004G007082F00AtanP5_exact hBridge19
def q11EdgeS004G007082F00AtanSeries : QI := ⟨((-2705279573188226157834373821135466314284810616826155405665979168532255012024613327958384688434719124327648006435165532458878081664359888707528922649397 : Rat) / (3465 * 2 ^ 494)), ((-2705279573027042402334513351801622193009106601957919468472338353577538005535481594719617491791415374663316815587885240266539066466066266557575352659147 : Rat) / (3465 * 2 ^ 494))⟩
def q11EdgeS004G007082F00AtanShifted : QI := ⟨((3882472544820537428266618627302006241397048403564772210057443023200364873782179402817765614155436023440497318231403262807705995036302606455393326372701915375318975707 : Rat) / (330448150634765625 * 2 ^ 494)), ((3882472544835909109084633468009317703144987485875243688318875583787562903846320616872867646271872735353633350386625640747772662971099987483465719413417052162405055269 : Rat) / (330448150634765625 * 2 ^ 494))⟩
def q11EdgeS004G007082F00AtanPositive : QI := ⟨((22666093010769265067852443013325430997035241386987818104127891699010884560886507033491455598029170545246351435296085931177451603929058967337607111165743381551210939611 : Rat) / (330448150634765625 * 2 ^ 494)), ((22666093010784636748754964562836218342234252613057924904650409357756942942807890269930166326044126693672900441256894244118055774335228801087028935735589251999127452453 : Rat) / (330448150634765625 * 2 ^ 494))⟩
def q11EdgeS004G007082F00AtanValue : QI := ⟨((1474535760205 : Rat) / 1099511627776), ((1474535760207 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_1c1fa498ce3984f1 : q11EdgeS004G007082F00AtanSeries.lo = N3.frac (-2705279573188226157834373821135466314284810616826155405665979168532255012024613327958384688434719124327648006435165532458878081664359888707528922649397) (((3465 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G007082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1b38e641e510db16 : q11EdgeS004G007082F00AtanSeries.hi = N3.frac (-2705279573027042402334513351801622193009106601957919468472338353577538005535481594719617491791415374663316815587885240266539066466066266557575352659147) (((3465 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G007082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082F00AtanSeries_exact : atser q11EdgeS004G007082F00AtanRatio = q11EdgeS004G007082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G007082F00AtanRatio q11EdgeS004G007082F00AtanDown q11EdgeS004G007082F00AtanUp q11EdgeS004G007082F00AtanH0 q11EdgeS004G007082F00AtanP6 q11EdgeS004G007082F00AtanSeries
    q11EdgeS004G007082F00AtanDown_exact q11EdgeS004G007082F00AtanUp_exact q11EdgeS004G007082F00AtanH0_exact q11EdgeS004G007082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G007082F00AtanDown = N3.frac (-4196281609) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G007082F00AtanUp = N3.frac (-16785126435) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G007082F00AtanH0 = N3.frac (8532334187210285206268080898665149514601254364526726747146083911094289438381058069457206655761731371557623087881793173) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_87612df52e901615
  have hBridge7 : q11EdgeS004G007082F00AtanP6 = N3.frac (29810928831064526249076149977540995322075233570464851006665013736745335827853598378740120431833575533368822637229281) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_5b9de004dc53cba0
  have hInt8 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-4196281609 : Int) * 1 < (0 : Int) * 274877906944 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4196281608 rfl
  have hBridge11 : q11EdgeS004G007082F00AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-4196281609 : Int) * (8532334187210285206268080898665149514601254364526726747146083911094289438381058069457206655761731371557623087881793173 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (-35804077031632482826707519398792759557356520658194485438017505152495757835201372710824320902085347240465599447432159457801655357 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G007082F00AtanDown * q11EdgeS004G007082F00AtanH0) = N3.frac (-35804077031632482826707519398792759557356520658194485438017505152495757835201372710824320902085347240465599447432159457801655357) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G007082F00AtanDown) = N3.frac (4196281609) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-4196281609) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (4196281609 : Int) * (29810928831064526249076149977540995322075233570464851006665013736745335827853598378740120431833575533368822637229281 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (125095052401003939391296001391281041713579334346121059860193533567236820250950844821179383958548371159387956246588110576593129 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G007082F00AtanDown) * q11EdgeS004G007082F00AtanP6) = N3.frac (125095052401003939391296001391281041713579334346121059860193533567236820250950844821179383958548371159387956246588110576593129) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (125095052401003939391296001391281041713579334346121059860193533567236820250950844821179383958548371159387956246588110576593129 : Int) * 1 * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (9622696338538764568561230876252387824121487257393927681553348735941293865457757293936875689119105473799073557429854659737933 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G007082F00AtanDown) * q11EdgeS004G007082F00AtanP6) / (13 : Rat)) = N3.frac (9622696338538764568561230876252387824121487257393927681553348735941293865457757293936875689119105473799073557429854659737933) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt32 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt33 : ((-35804077031632482826707519398792759557356520658194485438017505152495757835201372710824320902085347240465599447432159457801655357 : Int) * ((1 * 2 ^ 494 : Nat) : Int) - (9622696338538764568561230876252387824121487257393927681553348735941293865457757293936875689119105473799073557429854659737933 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((3465 * 2 ^ 494 : Nat) : Int) : Int) = (-2705279573188226157834373821135466314284810616826155405665979168532255012024613327958384688434719124327648006435165532458878081664359888707528922649397 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((1 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G007082F00AtanDown * q11EdgeS004G007082F00AtanH0) - (((-q11EdgeS004G007082F00AtanDown) * q11EdgeS004G007082F00AtanP6) / (13 : Rat))) = N3.frac (-2705279573188226157834373821135466314284810616826155405665979168532255012024613327958384688434719124327648006435165532458878081664359888707528922649397) (((3465 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt37 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt38 : ((-35804077031632482826707519398792759557356520658194485438017505152495757835201372710824320902085347240465599447432159457801655357 : Int) * ((1 * 2 ^ 494 : Nat) : Int) + (9622696338538764568561230876252387824121487257393927681553348735941293865457757293936875689119105473799073557429854659737933 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((3465 * 2 ^ 494 : Nat) : Int) : Int) = (-2705279573188226157834307135849840240646350487496182976618358006625561272105780163251644615268231502069601023886639937057944654084606899814736938773707 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((1 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G007082F00AtanDown * q11EdgeS004G007082F00AtanH0) + (((-q11EdgeS004G007082F00AtanDown) * q11EdgeS004G007082F00AtanP6) / (13 : Rat))) = N3.frac (-2705279573188226157834307135849840240646350487496182976618358006625561272105780163251644615268231502069601023886639937057944654084606899814736938773707) (((3465 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-16785126435 : Int) * 274877906944 - (-4196281609 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge44 : (q11EdgeS004G007082F00AtanUp - q11EdgeS004G007082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt48 : ((-2705279573188226157834307135849840240646350487496182976618358006625561272105780163251644615268231502069601023886639937057944654084606899814736938773707 : Int) * 1099511627776 + (1 : Int) * ((3465 * 2 ^ 494 : Nat) : Int)) * (((3465 * 2 ^ 494 : Nat) : Int) : Int) = (-2705279573027042402334513351801622193009106601957919468472338353577538005535481594719617491791415374663316815587885240266539066466066266557575352659147 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G007082F00AtanDown * q11EdgeS004G007082F00AtanH0) + (((-q11EdgeS004G007082F00AtanDown) * q11EdgeS004G007082F00AtanP6) / (13 : Rat))) + (q11EdgeS004G007082F00AtanUp - q11EdgeS004G007082F00AtanDown)) = N3.frac (-2705279573027042402334513351801622193009106601957919468472338353577538005535481594719617491791415374663316815587885240266539066466066266557575352659147) (((3465 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G007082F00AtanSeries.lo = N3.frac (-2705279573188226157834373821135466314284810616826155405665979168532255012024613327958384688434719124327648006435165532458878081664359888707528922649397) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1c1fa498ce3984f1
  have hBridge53 : q11EdgeS004G007082F00AtanSeries.hi = N3.frac (-2705279573027042402334513351801622193009106601957919468472338353577538005535481594719617491791415374663316815587885240266539066466066266557575352659147) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1b38e641e510db16
  have hInt54 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt55 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt56 : (-2705279573188226157834373821135466314284810616826155405665979168532255012024613327958384688434719124327648006435165532458878081664359888707528922649397 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) = (-2705279573188226157834373821135466314284810616826155405665979168532255012024613327958384688434719124327648006435165532458878081664359888707528922649397 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G007082F00AtanDown * q11EdgeS004G007082F00AtanH0) - (((-q11EdgeS004G007082F00AtanDown) * q11EdgeS004G007082F00AtanP6) / (13 : Rat))) = q11EdgeS004G007082F00AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt59 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt60 : (-2705279573027042402334513351801622193009106601957919468472338353577538005535481594719617491791415374663316815587885240266539066466066266557575352659147 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) = (-2705279573027042402334513351801622193009106601957919468472338353577538005535481594719617491791415374663316815587885240266539066466066266557575352659147 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G007082F00AtanDown * q11EdgeS004G007082F00AtanH0) + (((-q11EdgeS004G007082F00AtanDown) * q11EdgeS004G007082F00AtanP6) / (13 : Rat))) + (q11EdgeS004G007082F00AtanUp - q11EdgeS004G007082F00AtanDown)) = q11EdgeS004G007082F00AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_144903010830157c : q11EdgeS004G007082F00AtanShifted.lo = N3.frac (3882472544820537428266618627302006241397048403564772210057443023200364873782179402817765614155436023440497318231403262807705995036302606455393326372701915375318975707) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G007082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_88b8f53964f2e183 : q11EdgeS004G007082F00AtanShifted.hi = N3.frac (3882472544835909109084633468009317703144987485875243688318875583787562903846320616872867646271872735353633350386625640747772662971099987483465719413417052162405055269) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G007082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082F00AtanShifted_exact : atanS q11EdgeS004G007082F00AtanReduced = q11EdgeS004G007082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G007082F00AtanReduced q11EdgeS004G007082F00AtanRatio q11EdgeS004G007082F00AtanIndex q11EdgeS004G007082F00AtanSeries q11EdgeS004G007082F00AtanShifted
    q11EdgeS004G007082F00AtanIndex_exact q11EdgeS004G007082F00AtanRatio_exact q11EdgeS004G007082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G007082F00AtanSeries.lo = N3.frac (-2705279573188226157834373821135466314284810616826155405665979168532255012024613327958384688434719124327648006435165532458878081664359888707528922649397) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1c1fa498ce3984f1
  have hBridge9 : q11EdgeS004G007082F00AtanSeries.hi = N3.frac (-2705279573027042402334513351801622193009106601957919468472338353577538005535481594719617491791415374663316815587885240266539066466066266557575352659147) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1b38e641e510db16
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt12 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt13 : ((244978663126864154172 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) + (-2705279573188226157834373821135466314284810616826155405665979168532255012024613327958384688434719124327648006435165532458878081664359888707528922649397 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) = (3882472544820537428266618627302006241397048403564772210057443023200364873782179402817765614155436023440497318231403262807705995036302606455393326372701915375318975707 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G007082F00AtanSeries.lo) = N3.frac (3882472544820537428266618627302006241397048403564772210057443023200364873782179402817765614155436023440497318231403262807705995036302606455393326372701915375318975707) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt17 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt18 : ((244978663126864154174 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) + (-2705279573027042402334513351801622193009106601957919468472338353577538005535481594719617491791415374663316815587885240266539066466066266557575352659147 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) = (3882472544835909109084633468009317703144987485875243688318875583787562903846320616872867646271872735353633350386625640747772662971099987483465719413417052162405055269 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G007082F00AtanSeries.hi) = N3.frac (3882472544835909109084633468009317703144987485875243688318875583787562903846320616872867646271872735353633350386625640747772662971099987483465719413417052162405055269) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G007082F00AtanShifted.lo = N3.frac (3882472544820537428266618627302006241397048403564772210057443023200364873782179402817765614155436023440497318231403262807705995036302606455393326372701915375318975707) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_144903010830157c
  have hBridge21 : q11EdgeS004G007082F00AtanShifted.hi = N3.frac (3882472544835909109084633468009317703144987485875243688318875583787562903846320616872867646271872735353633350386625640747772662971099987483465719413417052162405055269) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_88b8f53964f2e183
  have hInt22 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt23 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt24 : (3882472544820537428266618627302006241397048403564772210057443023200364873782179402817765614155436023440497318231403262807705995036302606455393326372701915375318975707 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) = (3882472544820537428266618627302006241397048403564772210057443023200364873782179402817765614155436023440497318231403262807705995036302606455393326372701915375318975707 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G007082F00AtanSeries.lo) = q11EdgeS004G007082F00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt27 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt28 : (3882472544835909109084633468009317703144987485875243688318875583787562903846320616872867646271872735353633350386625640747772662971099987483465719413417052162405055269 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) = (3882472544835909109084633468009317703144987485875243688318875583787562903846320616872867646271872735353633350386625640747772662971099987483465719413417052162405055269 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G007082F00AtanSeries.hi) = q11EdgeS004G007082F00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G007082F00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_411d73bfedee420c : q11EdgeS004G007082F00AtanPositive.lo = N3.frac (22666093010769265067852443013325430997035241386987818104127891699010884560886507033491455598029170545246351435296085931177451603929058967337607111165743381551210939611) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G007082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3f2444c5083eeb52 : q11EdgeS004G007082F00AtanPositive.hi = N3.frac (22666093010784636748754964562836218342234252613057924904650409357756942942807890269930166326044126693672900441256894244118055774335228801087028935735589251999127452453) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G007082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082F00AtanPositive_exact : atanP q11EdgeS004G007082F00AtanMagnitude = q11EdgeS004G007082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G007082F00AtanMagnitude q11EdgeS004G007082F00AtanReduced q11EdgeS004G007082F00AtanShifted q11EdgeS004G007082F00AtanPositive
    q11EdgeS004G007082F00AtanReduced_exact q11EdgeS004G007082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G007082F00AtanMagnitude = N3.frac (587576379641656456341) (137399777870000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (137399777870000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137399777869999999999 rfl
  have hInt7 : (1 : Int) * 137399777870000000000 < (587576379641656456341 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 450176601771656456340 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G007082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G007082F00AtanShifted.lo = N3.frac (3882472544820537428266618627302006241397048403564772210057443023200364873782179402817765614155436023440497318231403262807705995036302606455393326372701915375318975707) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_144903010830157c
  have hBridge24 : q11EdgeS004G007082F00AtanShifted.hi = N3.frac (3882472544835909109084633468009317703144987485875243688318875583787562903846320616872867646271872735353633350386625640747772662971099987483465719413417052162405055269) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_88b8f53964f2e183
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt32 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt33 : ((157079632679489661923 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) - (3882472544835909109084633468009317703144987485875243688318875583787562903846320616872867646271872735353633350386625640747772662971099987483465719413417052162405055269 : Int) * 100000000000000000000) * (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) = (22666093010769265067852443013325430997035241386987818104127891699010884560886507033491455598029170545246351435296085931177451603929058967337607111165743381551210939611 : Int) * 100000000000000000000 * ((330448150634765625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G007082F00AtanShifted.hi) = N3.frac (22666093010769265067852443013325430997035241386987818104127891699010884560886507033491455598029170545246351435296085931177451603929058967337607111165743381551210939611) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt42 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt43 : ((314159265358979323847 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) - (3882472544820537428266618627302006241397048403564772210057443023200364873782179402817765614155436023440497318231403262807705995036302606455393326372701915375318975707 : Int) * 200000000000000000000) * (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) = (22666093010784636748754964562836218342234252613057924904650409357756942942807890269930166326044126693672900441256894244118055774335228801087028935735589251999127452453 : Int) * 200000000000000000000 * ((330448150634765625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G007082F00AtanShifted.lo) = N3.frac (22666093010784636748754964562836218342234252613057924904650409357756942942807890269930166326044126693672900441256894244118055774335228801087028935735589251999127452453) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G007082F00AtanPositive.lo = N3.frac (22666093010769265067852443013325430997035241386987818104127891699010884560886507033491455598029170545246351435296085931177451603929058967337607111165743381551210939611) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_411d73bfedee420c
  have hBridge46 : q11EdgeS004G007082F00AtanPositive.hi = N3.frac (22666093010784636748754964562836218342234252613057924904650409357756942942807890269930166326044126693672900441256894244118055774335228801087028935735589251999127452453) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3f2444c5083eeb52
  have hInt47 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt48 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt49 : (22666093010769265067852443013325430997035241386987818104127891699010884560886507033491455598029170545246351435296085931177451603929058967337607111165743381551210939611 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) = (22666093010769265067852443013325430997035241386987818104127891699010884560886507033491455598029170545246351435296085931177451603929058967337607111165743381551210939611 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G007082F00AtanShifted.hi) = q11EdgeS004G007082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt52 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt53 : (22666093010784636748754964562836218342234252613057924904650409357756942942807890269930166326044126693672900441256894244118055774335228801087028935735589251999127452453 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) = (22666093010784636748754964562836218342234252613057924904650409357756942942807890269930166326044126693672900441256894244118055774335228801087028935735589251999127452453 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G007082F00AtanShifted.lo) = q11EdgeS004G007082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G007082F00AtanValue_exact : atanI q11EdgeS004G007082F00AtanArgument = q11EdgeS004G007082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G007082F00AtanArgument q11EdgeS004G007082F00AtanMagnitude q11EdgeS004G007082F00AtanPositive q11EdgeS004G007082F00AtanValue
    q11EdgeS004G007082F00AtanMagnitude_exact q11EdgeS004G007082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G007082F00AtanArgument = N3.frac (587576379641656456341) (137399777870000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (137399777870000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137399777869999999999 rfl
  have hInt7 : (0 : Int) * 137399777870000000000 ≤ (587576379641656456341 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 587576379641656456341 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G007082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G007082F00AtanPositive.lo = N3.frac (22666093010769265067852443013325430997035241386987818104127891699010884560886507033491455598029170545246351435296085931177451603929058967337607111165743381551210939611) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_411d73bfedee420c
  have hBridge10 : q11EdgeS004G007082F00AtanPositive.hi = N3.frac (22666093010784636748754964562836218342234252613057924904650409357756942942807890269930166326044126693672900441256894244118055774335228801087028935735589251999127452453) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3f2444c5083eeb52
  have hInt11 : 0 < ((330448150634765625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt12 : (1474535760205 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) ≤ (22666093010769265067852443013325430997035241386987818104127891699010884560886507033491455598029170545246351435296085931177451603929058967337607111165743381551210939611 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1955782523526221977139753603129947069620872701830644845281025087545759334336491270799135440272667499904218076411510693225270124864898113733165898470588115629046235136 rfl
  have hInt13 : (22666093010769265067852443013325430997035241386987818104127891699010884560886507033491455598029170545246351435296085931177451603929058967337607111165743381551210939611 : Int) * 1099511627776 < ((1474535760205 : Int)+1) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 14945559237168954713074675148797117382596146929941425526167379389175979845367396031883459320844519500203282417862979851044616180961248618432920757529411884370953764863 rfl
  have hBridge14 : (rdn q11EdgeS004G007082F00AtanPositive.lo) = N3.frac (1474535760205) 1099511627776 := root129_rdn_cert (1474535760205 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((330448150634765625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt16 : ((1474535760207 : Int)-1) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) < (22666093010784636748754964562836218342234252613057924904650409357756942942807890269930166326044126693672900441256894244118055774335228801087028935735589251999127452453 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1955782653615766972448895242349334459444508806739292783415755141132792912878513786634980708889839217999792604173116757137264798372843013218223264090887378286074134527 rfl
  have hInt17 : (22666093010784636748754964562836218342234252613057924904650409357756942942807890269930166326044126693672900441256894244118055774335228801087028935735589251999127452453 : Int) * 1099511627776 ≤ (1474535760207 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 14945559107079409717765533509577729992772510825032777588032649335588946266825373516047614052227347782107707890101373787132621507453303718947863391909112621713925865472 rfl
  have hBridge18 : (rup q11EdgeS004G007082F00AtanPositive.hi) = N3.frac (1474535760207) 1099511627776 := root129_rup_cert (1474535760207 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G007082F00AtanValue.lo = N3.frac (1474535760205) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G007082F00AtanValue.hi = N3.frac (1474535760207) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1474535760205 : Int) * 1099511627776 = (1474535760205 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G007082F00AtanPositive.lo) = q11EdgeS004G007082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1474535760207 : Int) * 1099511627776 = (1474535760207 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G007082F00AtanPositive.hi) = q11EdgeS004G007082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G007082F00 : EV := ⟨⟨((491546900481 : Rat) / 549755813888), ((983093800967 : Rat) / 1099511627776)⟩, ⟨((2238893835399 : Rat) / 2199023255552), ((2238893835401 : Rat) / 2199023255552)⟩, ⟨((1474535760205 : Rat) / 1099511627776), ((1474535760207 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G007082F00AtU_exact : edge q11EdgeS004G007082F00U q11EdgeS004G007082Y = q11EdgeS004G007082F00 := by
  refine q11Edge082_exact q11EdgeS004G007082F00U q11EdgeS004G007082Y q11EdgeS004G007082F00LogArgument q11EdgeS004G007082F00AtanArgument q11EdgeS004G007082F00LogValue q11EdgeS004G007082F00AtanValue q11EdgeS004G007082F00
    q11EdgeS004G007082F00LogArgument_exact q11EdgeS004G007082F00AtanArgument_exact q11EdgeS004G007082F00LogValue_exact q11EdgeS004G007082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G007082F00U = N3.frac (587576379641656456341) (217999941800047045000) := rfl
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
  have hInt18 : (0 : Int) * 217999941800047045000 ≤ (587576379641656456341 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 587576379641656456341 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G007082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (43599988360009409 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43599988360009408 rfl
  have hInt22 : (0 : Int) * 43599988360009409 ≤ (27479955574000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27479955574000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G007082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G007082F00LogValue.lo = N3.frac (2238893835399) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G007082F00LogValue.hi = N3.frac (2238893835401) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2238893835399 : Int) * (2199023255552 : Int) = (2238893835399 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082F00LogValue.lo) = N3.frac (2238893835399) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2238893835401 : Int) * (2199023255552 : Int) = (2238893835401 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082F00LogValue.hi) = N3.frac (2238893835401) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G007082F00AtanValue.lo = N3.frac (1474535760205) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G007082F00AtanValue.hi = N3.frac (1474535760207) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2238893835399 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (39870579847 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082F00LogValue.lo) - (1 : Rat)) = N3.frac (39870579847) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (217999941800047045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (479386941727285979922657443840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (587576379641656456341 : Int) * (39870579847 : Int) * (479386941727285979922657443840000 : Int) = (23427010960713848989886909959827 : Int) * 217999941800047045000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G007082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082F00LogValue.lo) - (1 : Rat))) = N3.frac (23427010960713848989886909959827) (479386941727285979922657443840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (43599988360009409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (374521048224442171814576128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (27479955574000000 : Int) * (1474535760205 : Int) * (374521048224442171814576128 : Int) = (316563884239904040098984375 : Int) * 43599988360009409 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G007082Y * q11EdgeS004G007082F00AtanValue.lo) = N3.frac (316563884239904040098984375) (374521048224442171814576128) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (479386941727285979922657443840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (374521048224442171814576128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (479386941727285979922657443840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((23427010960713848989886909959827 : Int) * 374521048224442171814576128 + (316563884239904040098984375 : Int) * 479386941727285979922657443840000) * (479386941727285979922657443840000 : Int) = (428628782787791020316586909959827 : Int) * 479386941727285979922657443840000 * 374521048224442171814576128 := rfl
  have hBridge57 : ((q11EdgeS004G007082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G007082Y * q11EdgeS004G007082F00AtanValue.lo)) = N3.frac (428628782787791020316586909959827) (479386941727285979922657443840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2238893835401 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (39870579849 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082F00LogValue.hi) - (1 : Rat)) = N3.frac (39870579849) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (217999941800047045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (479386941727285979922657443840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (587576379641656456341 : Int) * (39870579849 : Int) * (479386941727285979922657443840000 : Int) = (23427010961889001749170222872509 : Int) * 217999941800047045000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G007082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082F00LogValue.hi) - (1 : Rat))) = N3.frac (23427010961889001749170222872509) (479386941727285979922657443840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (43599988360009409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (374521048224442171814576128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (27479955574000000 : Int) * (1474535760207 : Int) * (374521048224442171814576128 : Int) = (316563884240333414404828125 : Int) * 43599988360009409 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G007082Y * q11EdgeS004G007082F00AtanValue.hi) = N3.frac (316563884240333414404828125) (374521048224442171814576128) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (479386941727285979922657443840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (374521048224442171814576128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (479386941727285979922657443840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((23427010961889001749170222872509 : Int) * 374521048224442171814576128 + (316563884240333414404828125 : Int) * 479386941727285979922657443840000) * (479386941727285979922657443840000 : Int) = (428628782789515772187350222872509 : Int) * 479386941727285979922657443840000 * 374521048224442171814576128 := rfl
  have hBridge77 : ((q11EdgeS004G007082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G007082Y * q11EdgeS004G007082F00AtanValue.hi)) = N3.frac (428628782789515772187350222872509) (479386941727285979922657443840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (479386941727285979922657443840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (983093800962 : Int) * 479386941727285979922657443840000 ≤ (428628782787791020316586909959827 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 423260297068234973954678563274752 rfl
  have hInt80 : (428628782787791020316586909959827 : Int) * 1099511627776 < ((983093800962 : Int)+1) * 479386941727285979922657443840000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56126644659051005967978880565247 rfl
  have hBridge81 : (rdn ((q11EdgeS004G007082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G007082Y * q11EdgeS004G007082F00AtanValue.lo))) = N3.frac (983093800962) 1099511627776 := root129_rdn_cert (983093800962 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (479386941727285979922657443840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((983093800967 : Int)-1) * 479386941727285979922657443840000 < (428628782789515772187350222872509 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 402097267091762418509474361769983 rfl
  have hInt84 : (428628782789515772187350222872509 : Int) * 1099511627776 ≤ (983093800967 : Int) * 479386941727285979922657443840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 77289674635523561413183082070016 rfl
  have hBridge85 : (rup ((q11EdgeS004G007082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G007082Y * q11EdgeS004G007082F00AtanValue.hi))) = N3.frac (983093800967) 1099511627776 := root129_rup_cert (983093800967 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G007082F00.g.lo = N3.frac (491546900481) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (983093800962 : Int) * 549755813888 = (491546900481 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G007082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G007082Y * q11EdgeS004G007082F00AtanValue.lo))) = q11EdgeS004G007082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G007082F00.g.hi = N3.frac (983093800967) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (983093800967 : Int) * 1099511627776 = (983093800967 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G007082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G007082Y * q11EdgeS004G007082F00AtanValue.hi))) = q11EdgeS004G007082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G007082F00.l.lo = N3.frac (2238893835399) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2238893835399 : Int) * 2199023255552 = (2238893835399 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082F00LogValue.lo) = q11EdgeS004G007082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G007082F00.l.hi = N3.frac (2238893835401) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2238893835401 : Int) * 2199023255552 = (2238893835401 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082F00LogValue.hi) = q11EdgeS004G007082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G007082F00.a.lo = N3.frac (1474535760205) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1474535760205 : Int) * 1099511627776 = (1474535760205 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G007082F00AtanValue.lo = q11EdgeS004G007082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G007082F00.a.hi = N3.frac (1474535760207) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1474535760207 : Int) * 1099511627776 = (1474535760207 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G007082F00AtanValue.hi = q11EdgeS004G007082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G007082F00_exact : edge (q11EdgeS004G007082X + frequencyEdge 0) q11EdgeS004G007082Y = q11EdgeS004G007082F00 := by
  rw [q11EdgeS004G007082F00U_exact]
  exact q11EdgeS004G007082F00AtU_exact

end Li2Lean.P0.Q11Data
end
