/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G013.Coordinates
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
def q11EdgeS000G013082F00U : Rat := ((36330468822250444581 : Rat) / 12501340258005845000)
def q11EdgeS000G013082F00LogArgument : Rat := ((1319990820432117252823631429652152265561 : Rat) / 156283508246437647231616054164025000000)
def q11EdgeS000G013082F00AtanArgument : Rat := ((12110156274083481527 : Rat) / 98801477500000000)
theorem q11EdgeS000G013082F00U_exact : q11EdgeS000G013082X + frequencyEdge 0 = q11EdgeS000G013082F00U := by
  have hBridge1 : q11EdgeS000G013082X = N3.frac (30079798693247522081) (12501340258005845000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (12501340258005845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12501340258005845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((30079798693247522081 : Int) * 2 + (1 : Int) * 12501340258005845000) * (12501340258005845000 : Int) = (36330468822250444581 : Int) * 12501340258005845000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G013082X + frequencyEdge 0) = N3.frac (36330468822250444581) (12501340258005845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G013082F00U = N3.frac (36330468822250444581) (12501340258005845000) := rfl
  have hInt9 : (12501340258005845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12501340258005845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (36330468822250444581 : Int) * 12501340258005845000 = (36330468822250444581 : Int) * 12501340258005845000 := rfl
  have hBridge12 : (q11EdgeS000G013082X + frequencyEdge 0) = q11EdgeS000G013082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G013082F00LogArgument_exact : q11EdgeS000G013082F00U ^ 2 + q11EdgeS000G013082Y ^ 2 = q11EdgeS000G013082F00LogArgument := by
  have hBridge1 : q11EdgeS000G013082F00U = N3.frac (36330468822250444581) (12501340258005845000) := rfl
  have hInt2 : (12501340258005845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (12501340258005845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (156283508246437647231616054164025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (36330468822250444581 : Int) * (36330468822250444581 : Int) * (156283508246437647231616054164025000000 : Int) = (1319902964844511605767381429652152265561 : Int) * 12501340258005845000 * 12501340258005845000 := rfl
  have hBridge6 : (q11EdgeS000G013082F00U * q11EdgeS000G013082F00U) = N3.frac (1319902964844511605767381429652152265561) (156283508246437647231616054164025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082F00U ^ 2) = (q11EdgeS000G013082F00U * q11EdgeS000G013082F00U) := pow_two q11EdgeS000G013082F00U
  have hBridge8 : (q11EdgeS000G013082F00U ^ 2) = N3.frac (1319902964844511605767381429652152265561) (156283508246437647231616054164025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082Y = N3.frac (59280886500000) (2500268051601169) := rfl
  have hInt10 : (2500268051601169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2500268051601169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6251340329857505889264642166561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (59280886500000 : Int) * (59280886500000 : Int) * (6251340329857505889264642166561 : Int) = (3514223504225882250000000000 : Int) * 2500268051601169 * 2500268051601169 := rfl
  have hBridge14 : (q11EdgeS000G013082Y * q11EdgeS000G013082Y) = N3.frac (3514223504225882250000000000) (6251340329857505889264642166561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G013082Y ^ 2) = (q11EdgeS000G013082Y * q11EdgeS000G013082Y) := pow_two q11EdgeS000G013082Y
  have hBridge16 : (q11EdgeS000G013082Y ^ 2) = N3.frac (3514223504225882250000000000) (6251340329857505889264642166561) := hBridge15.trans hBridge14
  have hInt17 : (156283508246437647231616054164025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6251340329857505889264642166561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (156283508246437647231616054164025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1319902964844511605767381429652152265561 : Int) * 6251340329857505889264642166561 + (3514223504225882250000000000 : Int) * 156283508246437647231616054164025000000) * (156283508246437647231616054164025000000 : Int) = (1319990820432117252823631429652152265561 : Int) * 156283508246437647231616054164025000000 * 6251340329857505889264642166561 := rfl
  have hBridge21 : ((q11EdgeS000G013082F00U ^ 2) + (q11EdgeS000G013082Y ^ 2)) = N3.frac (1319990820432117252823631429652152265561) (156283508246437647231616054164025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G013082F00LogArgument = N3.frac (1319990820432117252823631429652152265561) (156283508246437647231616054164025000000) := rfl
  have hInt23 : (156283508246437647231616054164025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (156283508246437647231616054164025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1319990820432117252823631429652152265561 : Int) * 156283508246437647231616054164025000000 = (1319990820432117252823631429652152265561 : Int) * 156283508246437647231616054164025000000 := rfl
  have hBridge26 : ((q11EdgeS000G013082F00U ^ 2) + (q11EdgeS000G013082Y ^ 2)) = q11EdgeS000G013082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G013082F00AtanArgument_exact : q11EdgeS000G013082F00U / q11EdgeS000G013082Y = q11EdgeS000G013082F00AtanArgument := by
  have hBridge1 : q11EdgeS000G013082F00U = N3.frac (36330468822250444581) (12501340258005845000) := rfl
  have hBridge2 : q11EdgeS000G013082Y = N3.frac (59280886500000) (2500268051601169) := rfl
  have hInt3 : (12501340258005845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2500268051601169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (98801477500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (59280886500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (36330468822250444581 : Int) * 2500268051601169 * (98801477500000000 : Int) = (12110156274083481527 : Int) * 12501340258005845000 * (59280886500000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G013082F00U / q11EdgeS000G013082Y) = N3.frac (12110156274083481527) (98801477500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G013082F00AtanArgument = N3.frac (12110156274083481527) (98801477500000000) := rfl
  have hInt10 : (98801477500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (98801477500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12110156274083481527 : Int) * 98801477500000000 = (12110156274083481527 : Int) * 98801477500000000 := rfl
  have hBridge13 : (q11EdgeS000G013082F00U / q11EdgeS000G013082Y) = q11EdgeS000G013082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G013082F00LogK : Int := 3
def q11EdgeS000G013082F00LogDown : Rat := ((1160827261867 : Rat) / 1099511627776)
def q11EdgeS000G013082F00LogUp : Rat := ((290206815467 : Rat) / 274877906944)
def q11EdgeS000G013082F00LogY : Rat := ((61315634091 : Rat) / 2260338889643)
theorem q11EdgeS000G013082F00LogK_exact : logRed q11EdgeS000G013082F00LogArgument = q11EdgeS000G013082F00LogK := by
  have hBridge1 : q11EdgeS000G013082F00LogArgument = N3.frac (1319990820432117252823631429652152265561) (156283508246437647231616054164025000000) := rfl
  have hInt2 : (156283508246437647231616054164025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (48041842789819110605758496642020592041 : Int) * 1319990820432117252823631429652152265561 + (-405767647468008590019385973230717595387 : Int) * 156283508246437647231616054164025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G013082F00LogArgument.num = (1319990820432117252823631429652152265561 : Int) ∧ q11EdgeS000G013082F00LogArgument.den = (156283508246437647231616054164025000000 : Nat) := N3.canonical hInt2 (48041842789819110605758496642020592041) (-405767647468008590019385973230717595387) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 129 ≤ 1319990820432117252823631429652152265561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1319990820432117252823631429652152265561 : Nat) < 2 ^ (129 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1319990820432117252823631429652152265561 = 129 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 126 ≤ 156283508246437647231616054164025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (156283508246437647231616054164025000000 : Nat) < 2 ^ (126 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 156283508246437647231616054164025000000 = 126 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (156283508246437647231616054164025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1250268065971501177852928433312200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1319990820432117252823631429652152265561 : Int) * 1 * (1250268065971501177852928433312200000000 : Int) = (1319990820432117252823631429652152265561 : Int) * 156283508246437647231616054164025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS000G013082F00LogArgument / pow2z (3 : Int)) = N3.frac (1319990820432117252823631429652152265561) (1250268065971501177852928433312200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1250268065971501177852928433312200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1250268065971501177852928433312199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1319990820432117252823631429652152265561 : Int) * 3 ≤ (4 : Int) * 1250268065971501177852928433312200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1041099802589652952940819444292343203317 rfl
  have hBridge42 : (q11EdgeS000G013082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1250268065971501177852928433312200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1250268065971501177852928433312199999999 rfl
  have hInt45 : (2 : Int) * 1250268065971501177852928433312200000000 ≤ (1319990820432117252823631429652152265561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1459436329353349402765037422332056796683 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G013082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (129 : Int) - 126 = 3 := rfl
  have he : (Nat.log2 q11EdgeS000G013082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G013082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1319990820432117252823631429652152265561 : Int) - (Nat.log2 156283508246437647231616054164025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G013082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS000G013082F00LogDown_exact : rdn (q11EdgeS000G013082F00LogArgument / pow2z q11EdgeS000G013082F00LogK) = q11EdgeS000G013082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G013082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G013082F00LogK]
  have hBridge8 : pow2z q11EdgeS000G013082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082F00LogArgument = N3.frac (1319990820432117252823631429652152265561) (156283508246437647231616054164025000000) := rfl
  have hInt10 : (156283508246437647231616054164025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1250268065971501177852928433312200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1319990820432117252823631429652152265561 : Int) * 1 * (1250268065971501177852928433312200000000 : Int) = (1319990820432117252823631429652152265561 : Int) * 156283508246437647231616054164025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G013082F00LogArgument / pow2z q11EdgeS000G013082F00LogK) = N3.frac (1319990820432117252823631429652152265561) (1250268065971501177852928433312200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1250268065971501177852928433312200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1160827261867 : Int) * 1250268065971501177852928433312200000000 ≤ (1319990820432117252823631429652152265561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1247530819624030187000735402903935822336 rfl
  have hInt18 : (1319990820432117252823631429652152265561 : Int) * 1099511627776 < ((1160827261867 : Int)+1) * 1250268065971501177852928433312200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2737246347470990852193030408264177663 rfl
  have hBridge19 : (rdn (q11EdgeS000G013082F00LogArgument / pow2z q11EdgeS000G013082F00LogK)) = N3.frac (1160827261867) 1099511627776 := root129_rdn_cert (1160827261867 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G013082F00LogDown = N3.frac (1160827261867) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1160827261867 : Int) * 1099511627776 = (1160827261867 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G013082F00LogArgument / pow2z q11EdgeS000G013082F00LogK)) = q11EdgeS000G013082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G013082F00LogUp_exact : rup (q11EdgeS000G013082F00LogArgument / pow2z q11EdgeS000G013082F00LogK) = q11EdgeS000G013082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G013082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G013082F00LogK]
  have hBridge8 : pow2z q11EdgeS000G013082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082F00LogArgument = N3.frac (1319990820432117252823631429652152265561) (156283508246437647231616054164025000000) := rfl
  have hInt10 : (156283508246437647231616054164025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1250268065971501177852928433312200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1319990820432117252823631429652152265561 : Int) * 1 * (1250268065971501177852928433312200000000 : Int) = (1319990820432117252823631429652152265561 : Int) * 156283508246437647231616054164025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G013082F00LogArgument / pow2z q11EdgeS000G013082F00LogK) = N3.frac (1319990820432117252823631429652152265561) (1250268065971501177852928433312200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1250268065971501177852928433312200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1160827261868 : Int)-1) * 1250268065971501177852928433312200000000 < (1319990820432117252823631429652152265561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1247530819624030187000735402903935822335 rfl
  have hInt18 : (1319990820432117252823631429652152265561 : Int) * 1099511627776 ≤ (1160827261868 : Int) * 1250268065971501177852928433312200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2737246347470990852193030408264177664 rfl
  have hBridge19 : (rup (q11EdgeS000G013082F00LogArgument / pow2z q11EdgeS000G013082F00LogK)) = N3.frac (1160827261868) 1099511627776 := root129_rup_cert (1160827261868 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G013082F00LogUp = N3.frac (290206815467) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1160827261868 : Int) * 274877906944 = (290206815467 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G013082F00LogArgument / pow2z q11EdgeS000G013082F00LogK)) = q11EdgeS000G013082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G013082F00LogY_exact : logCoordinate q11EdgeS000G013082F00LogDown = q11EdgeS000G013082F00LogY := by
  have hBridge1 : q11EdgeS000G013082F00LogDown = N3.frac (1160827261867) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1160827261867 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (61315634091 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G013082F00LogDown - (1 : Rat)) = N3.frac (61315634091) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1160827261867 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2260338889643 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G013082F00LogDown + (1 : Rat)) = N3.frac (2260338889643) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2260338889643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2260338889643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (61315634091 : Int) * 1099511627776 * (2260338889643 : Int) = (61315634091 : Int) * 1099511627776 * (2260338889643 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G013082F00LogDown - (1 : Rat)) / (q11EdgeS000G013082F00LogDown + (1 : Rat))) = N3.frac (61315634091) (2260338889643) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G013082F00LogDown = ((q11EdgeS000G013082F00LogDown - (1 : Rat)) / (q11EdgeS000G013082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G013082F00LogDown = N3.frac (61315634091) (2260338889643) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G013082F00LogY = N3.frac (61315634091) (2260338889643) := rfl
  have hInt23 : (2260338889643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2260338889643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (61315634091 : Int) * 2260338889643 = (61315634091 : Int) * 2260338889643 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G013082F00LogDown = q11EdgeS000G013082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G013082F00LogH0 : Rat := ((1340611259073113705387967941776904725730688109720114525552145559028260291381636698811114059459893345529180304559064956596614188 : Rat) / 1340282360350447438551639998584009645300862088012178803611072409836566413153561460538291412792825818028165225902555425787715865)
def q11EdgeS000G013082F00LogH1 : Rat := ((262446625991181436154611677837257207118883776809221569502739366471419276836745513646839258789011541249 : Rat) / 786992225464700669827411528174505611954267776504499663938874596181374730206651143354730291363499957155)
def q11EdgeS000G013082F00LogH2 : Rat := ((10274493238991483356040164917922654252473693304925697488772971914097774250848 : Rat) / 51345462822221802417084363988069321854711097804309325818252722951009651141865)
def q11EdgeS000G013082F00LogH3 : Rat := ((287299952901118959787239116822200440720752865093895 : Rat) / 2009948612291401370670747050372932292852505860905277)
def q11EdgeS000G013082F00LogH4 : Rat := ((56234287319213884071908468 : Rat) / 505804057707222463134077451)
def q11EdgeS000G013082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G013082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G013082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G013082F00LogP1 : Rat := ((3759606983981401396281 : Rat) / 5109131896032550132667449)
def q11EdgeS000G013082F00LogP2 : Rat := ((14134644674001729375131144361068296400630961 : Rat) / 26103228731057160658061650004843276530552024167601)
def q11EdgeS000G013082F00LogP3 : Rat := ((53140708832472420331820374149215839201167732285981854694798856041 : Rat) / 133364838499277408875543802566413822999249604686517729398059020651973119849)
def q11EdgeS000G013082F00LogP4 : Rat := ((199788180060285454481973558380136601559439610089919122033002109152660986730078911783521 : Rat) / 681378550185888025824598725692212651042656083553679362717640343014177255590174150090675576938095201)
def q11EdgeS000G013082F00LogP5 : Rat := ((751125037071582954515360425491363255455545977006805384458648728349622360026714475045901192412803533406485401 : Rat) / 3481252884027136204030233762555869208573667761070594295093694571004068605593666131268289383877469657216013573772871235812249)
def q11EdgeS000G013082F00LogP6 : Rat := ((2823934935217612306823389835347474536639477665642593474492406559194257169478200259799025434794164144601984522114010383882242193681 : Rat) / 17786180147938345752771253795824472928733828318490641185479109520281477460930700800208964582198167393962820301879934729968568573939924965638517782801)
theorem q11EdgeS000G013082F00LogH6_exact : hsum (q11EdgeS000G013082F00LogY ^ 2) 6 0 = q11EdgeS000G013082F00LogH6 := by
  have hBridge1 : q11EdgeS000G013082F00LogY = N3.frac (61315634091) (2260338889643) := rfl
  have hInt2 : (2260338889643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2260338889643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5109131896032550132667449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (61315634091 : Int) * (61315634091 : Int) * (5109131896032550132667449 : Int) = (3759606983981401396281 : Int) * 2260338889643 * 2260338889643 := rfl
  have hBridge6 : (q11EdgeS000G013082F00LogY * q11EdgeS000G013082F00LogY) = N3.frac (3759606983981401396281) (5109131896032550132667449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082F00LogY ^ 2) = (q11EdgeS000G013082F00LogY * q11EdgeS000G013082F00LogY) := pow_two q11EdgeS000G013082F00LogY
  have hBridge8 : (q11EdgeS000G013082F00LogY ^ 2) = N3.frac (3759606983981401396281) (5109131896032550132667449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G013082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G013082F00LogH5_exact : hsum (q11EdgeS000G013082F00LogY ^ 2) 5 1 = q11EdgeS000G013082F00LogH5 := by
  have hBridge1 : q11EdgeS000G013082F00LogY = N3.frac (61315634091) (2260338889643) := rfl
  have hInt2 : (2260338889643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2260338889643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5109131896032550132667449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (61315634091 : Int) * (61315634091 : Int) * (5109131896032550132667449 : Int) = (3759606983981401396281 : Int) * 2260338889643 * 2260338889643 := rfl
  have hBridge6 : (q11EdgeS000G013082F00LogY * q11EdgeS000G013082F00LogY) = N3.frac (3759606983981401396281) (5109131896032550132667449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082F00LogY ^ 2) = (q11EdgeS000G013082F00LogY * q11EdgeS000G013082F00LogY) := pow_two q11EdgeS000G013082F00LogY
  have hBridge8 : (q11EdgeS000G013082F00LogY ^ 2) = N3.frac (3759606983981401396281) (5109131896032550132667449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G013082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5109131896032550132667449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3759606983981401396281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5109131896032550132667449 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G013082F00LogY ^ 2) * q11EdgeS000G013082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G013082F00LogY ^ 2) * q11EdgeS000G013082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G013082F00LogY ^ 2) * q11EdgeS000G013082F00LogH6)) = q11EdgeS000G013082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G013082F00LogY ^ 2) 5 0 q11EdgeS000G013082F00LogH6 q11EdgeS000G013082F00LogH5 q11EdgeS000G013082F00LogH6_exact hBridge32
theorem q11EdgeS000G013082F00LogH4_exact : hsum (q11EdgeS000G013082F00LogY ^ 2) 4 2 = q11EdgeS000G013082F00LogH4 := by
  have hBridge1 : q11EdgeS000G013082F00LogY = N3.frac (61315634091) (2260338889643) := rfl
  have hInt2 : (2260338889643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2260338889643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5109131896032550132667449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (61315634091 : Int) * (61315634091 : Int) * (5109131896032550132667449 : Int) = (3759606983981401396281 : Int) * 2260338889643 * 2260338889643 := rfl
  have hBridge6 : (q11EdgeS000G013082F00LogY * q11EdgeS000G013082F00LogY) = N3.frac (3759606983981401396281) (5109131896032550132667449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082F00LogY ^ 2) = (q11EdgeS000G013082F00LogY * q11EdgeS000G013082F00LogY) := pow_two q11EdgeS000G013082F00LogY
  have hBridge8 : (q11EdgeS000G013082F00LogY ^ 2) = N3.frac (3759606983981401396281) (5109131896032550132667449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082F00LogH4 = N3.frac (56234287319213884071908468) (505804057707222463134077451) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G013082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5109131896032550132667449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (56200450856358051459341939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3759606983981401396281 : Int) * (1 : Int) * (56200450856358051459341939 : Int) = (3759606983981401396281 : Int) * 5109131896032550132667449 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G013082F00LogY ^ 2) * q11EdgeS000G013082F00LogH5) = N3.frac (3759606983981401396281) (56200450856358051459341939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (56200450856358051459341939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (505804057707222463134077451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 56200450856358051459341939 + (3759606983981401396281 : Int) * 9) * (505804057707222463134077451 : Int) = (56234287319213884071908468 : Int) * 9 * 56200450856358051459341939 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G013082F00LogY ^ 2) * q11EdgeS000G013082F00LogH5)) = N3.frac (56234287319213884071908468) (505804057707222463134077451) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (505804057707222463134077451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (505804057707222463134077451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (56234287319213884071908468 : Int) * 505804057707222463134077451 = (56234287319213884071908468 : Int) * 505804057707222463134077451 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G013082F00LogY ^ 2) * q11EdgeS000G013082F00LogH5)) = q11EdgeS000G013082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G013082F00LogY ^ 2) 4 1 q11EdgeS000G013082F00LogH5 q11EdgeS000G013082F00LogH4 q11EdgeS000G013082F00LogH5_exact hBridge32
theorem q11EdgeS000G013082F00LogH3_exact : hsum (q11EdgeS000G013082F00LogY ^ 2) 3 3 = q11EdgeS000G013082F00LogH3 := by
  have hBridge1 : q11EdgeS000G013082F00LogY = N3.frac (61315634091) (2260338889643) := rfl
  have hInt2 : (2260338889643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2260338889643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5109131896032550132667449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (61315634091 : Int) * (61315634091 : Int) * (5109131896032550132667449 : Int) = (3759606983981401396281 : Int) * 2260338889643 * 2260338889643 := rfl
  have hBridge6 : (q11EdgeS000G013082F00LogY * q11EdgeS000G013082F00LogY) = N3.frac (3759606983981401396281) (5109131896032550132667449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082F00LogY ^ 2) = (q11EdgeS000G013082F00LogY * q11EdgeS000G013082F00LogY) := pow_two q11EdgeS000G013082F00LogY
  have hBridge8 : (q11EdgeS000G013082F00LogY ^ 2) = N3.frac (3759606983981401396281) (5109131896032550132667449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082F00LogH3 = N3.frac (287299952901118959787239116822200440720752865093895) (2009948612291401370670747050372932292852505860905277) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G013082F00LogH4 = N3.frac (56234287319213884071908468) (505804057707222463134077451) := rfl
  have hInt19 : (5109131896032550132667449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (505804057707222463134077451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (287135516041628767238678150053276041836072265843611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3759606983981401396281 : Int) * (56234287319213884071908468 : Int) * (287135516041628767238678150053276041836072265843611 : Int) = (23490979927170364080138109846342697811514178612 : Int) * 5109131896032550132667449 * 505804057707222463134077451 := rfl
  have hBridge23 : ((q11EdgeS000G013082F00LogY ^ 2) * q11EdgeS000G013082F00LogH4) = N3.frac (23490979927170364080138109846342697811514178612) (287135516041628767238678150053276041836072265843611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (287135516041628767238678150053276041836072265843611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2009948612291401370670747050372932292852505860905277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 287135516041628767238678150053276041836072265843611 + (23490979927170364080138109846342697811514178612 : Int) * 7) * (2009948612291401370670747050372932292852505860905277 : Int) = (287299952901118959787239116822200440720752865093895 : Int) * 7 * 287135516041628767238678150053276041836072265843611 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G013082F00LogY ^ 2) * q11EdgeS000G013082F00LogH4)) = N3.frac (287299952901118959787239116822200440720752865093895) (2009948612291401370670747050372932292852505860905277) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2009948612291401370670747050372932292852505860905277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2009948612291401370670747050372932292852505860905277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (287299952901118959787239116822200440720752865093895 : Int) * 2009948612291401370670747050372932292852505860905277 = (287299952901118959787239116822200440720752865093895 : Int) * 2009948612291401370670747050372932292852505860905277 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G013082F00LogY ^ 2) * q11EdgeS000G013082F00LogH4)) = q11EdgeS000G013082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G013082F00LogY ^ 2) 3 2 q11EdgeS000G013082F00LogH4 q11EdgeS000G013082F00LogH3 q11EdgeS000G013082F00LogH4_exact hBridge32
theorem q11EdgeS000G013082F00LogH2_exact : hsum (q11EdgeS000G013082F00LogY ^ 2) 2 4 = q11EdgeS000G013082F00LogH2 := by
  have hBridge1 : q11EdgeS000G013082F00LogY = N3.frac (61315634091) (2260338889643) := rfl
  have hInt2 : (2260338889643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2260338889643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5109131896032550132667449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (61315634091 : Int) * (61315634091 : Int) * (5109131896032550132667449 : Int) = (3759606983981401396281 : Int) * 2260338889643 * 2260338889643 := rfl
  have hBridge6 : (q11EdgeS000G013082F00LogY * q11EdgeS000G013082F00LogY) = N3.frac (3759606983981401396281) (5109131896032550132667449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082F00LogY ^ 2) = (q11EdgeS000G013082F00LogY * q11EdgeS000G013082F00LogY) := pow_two q11EdgeS000G013082F00LogY
  have hBridge8 : (q11EdgeS000G013082F00LogY ^ 2) = N3.frac (3759606983981401396281) (5109131896032550132667449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082F00LogH2 = N3.frac (10274493238991483356040164917922654252473693304925697488772971914097774250848) (51345462822221802417084363988069321854711097804309325818252722951009651141865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G013082F00LogH3 = N3.frac (287299952901118959787239116822200440720752865093895) (2009948612291401370670747050372932292852505860905277) := rfl
  have hInt19 : (5109131896032550132667449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2009948612291401370670747050372932292852505860905277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10269092564444360483416872797613864370942219560861865163650544590201930228373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3759606983981401396281 : Int) * (287299952901118959787239116822200440720752865093895 : Int) * (10269092564444360483416872797613864370942219560861865163650544590201930228373 : Int) = (1080134909424574524658424061757976306294748812766465024485464779168804495 : Int) * 5109131896032550132667449 * 2009948612291401370670747050372932292852505860905277 := rfl
  have hBridge23 : ((q11EdgeS000G013082F00LogY ^ 2) * q11EdgeS000G013082F00LogH3) = N3.frac (1080134909424574524658424061757976306294748812766465024485464779168804495) (10269092564444360483416872797613864370942219560861865163650544590201930228373) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10269092564444360483416872797613864370942219560861865163650544590201930228373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (51345462822221802417084363988069321854711097804309325818252722951009651141865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10269092564444360483416872797613864370942219560861865163650544590201930228373 + (1080134909424574524658424061757976306294748812766465024485464779168804495 : Int) * 5) * (51345462822221802417084363988069321854711097804309325818252722951009651141865 : Int) = (10274493238991483356040164917922654252473693304925697488772971914097774250848 : Int) * 5 * 10269092564444360483416872797613864370942219560861865163650544590201930228373 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G013082F00LogY ^ 2) * q11EdgeS000G013082F00LogH3)) = N3.frac (10274493238991483356040164917922654252473693304925697488772971914097774250848) (51345462822221802417084363988069321854711097804309325818252722951009651141865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (51345462822221802417084363988069321854711097804309325818252722951009651141865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (51345462822221802417084363988069321854711097804309325818252722951009651141865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10274493238991483356040164917922654252473693304925697488772971914097774250848 : Int) * 51345462822221802417084363988069321854711097804309325818252722951009651141865 = (10274493238991483356040164917922654252473693304925697488772971914097774250848 : Int) * 51345462822221802417084363988069321854711097804309325818252722951009651141865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G013082F00LogY ^ 2) * q11EdgeS000G013082F00LogH3)) = q11EdgeS000G013082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G013082F00LogY ^ 2) 2 3 q11EdgeS000G013082F00LogH3 q11EdgeS000G013082F00LogH2 q11EdgeS000G013082F00LogH3_exact hBridge32
theorem q11EdgeS000G013082F00LogH1_exact : hsum (q11EdgeS000G013082F00LogY ^ 2) 1 5 = q11EdgeS000G013082F00LogH1 := by
  have hBridge1 : q11EdgeS000G013082F00LogY = N3.frac (61315634091) (2260338889643) := rfl
  have hInt2 : (2260338889643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2260338889643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5109131896032550132667449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (61315634091 : Int) * (61315634091 : Int) * (5109131896032550132667449 : Int) = (3759606983981401396281 : Int) * 2260338889643 * 2260338889643 := rfl
  have hBridge6 : (q11EdgeS000G013082F00LogY * q11EdgeS000G013082F00LogY) = N3.frac (3759606983981401396281) (5109131896032550132667449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082F00LogY ^ 2) = (q11EdgeS000G013082F00LogY * q11EdgeS000G013082F00LogY) := pow_two q11EdgeS000G013082F00LogY
  have hBridge8 : (q11EdgeS000G013082F00LogY ^ 2) = N3.frac (3759606983981401396281) (5109131896032550132667449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082F00LogH1 = N3.frac (262446625991181436154611677837257207118883776809221569502739366471419276836745513646839258789011541249) (786992225464700669827411528174505611954267776504499663938874596181374730206651143354730291363499957155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G013082F00LogH2 = N3.frac (10274493238991483356040164917922654252473693304925697488772971914097774250848) (51345462822221802417084363988069321854711097804309325818252722951009651141865) := rfl
  have hInt19 : (5109131896032550132667449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (51345462822221802417084363988069321854711097804309325818252722951009651141865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (262330741821566889942470509391501870651422592168166554646291532060458243402217047784910097121166652385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3759606983981401396281 : Int) * (10274493238991483356040164917922654252473693304925697488772971914097774250848 : Int) * (262330741821566889942470509391501870651422592168166554646291532060458243402217047784910097121166652385 : Int) = (38628056538182070713722815251778822487061547018338285482611470320344478176155287309720555948296288 : Int) * 5109131896032550132667449 * 51345462822221802417084363988069321854711097804309325818252722951009651141865 := rfl
  have hBridge23 : ((q11EdgeS000G013082F00LogY ^ 2) * q11EdgeS000G013082F00LogH2) = N3.frac (38628056538182070713722815251778822487061547018338285482611470320344478176155287309720555948296288) (262330741821566889942470509391501870651422592168166554646291532060458243402217047784910097121166652385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (262330741821566889942470509391501870651422592168166554646291532060458243402217047784910097121166652385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (786992225464700669827411528174505611954267776504499663938874596181374730206651143354730291363499957155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 262330741821566889942470509391501870651422592168166554646291532060458243402217047784910097121166652385 + (38628056538182070713722815251778822487061547018338285482611470320344478176155287309720555948296288 : Int) * 3) * (786992225464700669827411528174505611954267776504499663938874596181374730206651143354730291363499957155 : Int) = (262446625991181436154611677837257207118883776809221569502739366471419276836745513646839258789011541249 : Int) * 3 * 262330741821566889942470509391501870651422592168166554646291532060458243402217047784910097121166652385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G013082F00LogY ^ 2) * q11EdgeS000G013082F00LogH2)) = N3.frac (262446625991181436154611677837257207118883776809221569502739366471419276836745513646839258789011541249) (786992225464700669827411528174505611954267776504499663938874596181374730206651143354730291363499957155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (786992225464700669827411528174505611954267776504499663938874596181374730206651143354730291363499957155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (786992225464700669827411528174505611954267776504499663938874596181374730206651143354730291363499957155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (262446625991181436154611677837257207118883776809221569502739366471419276836745513646839258789011541249 : Int) * 786992225464700669827411528174505611954267776504499663938874596181374730206651143354730291363499957155 = (262446625991181436154611677837257207118883776809221569502739366471419276836745513646839258789011541249 : Int) * 786992225464700669827411528174505611954267776504499663938874596181374730206651143354730291363499957155 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G013082F00LogY ^ 2) * q11EdgeS000G013082F00LogH2)) = q11EdgeS000G013082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G013082F00LogY ^ 2) 1 4 q11EdgeS000G013082F00LogH2 q11EdgeS000G013082F00LogH1 q11EdgeS000G013082F00LogH2_exact hBridge32
theorem q11EdgeS000G013082F00LogH0_exact : hsum (q11EdgeS000G013082F00LogY ^ 2) 0 6 = q11EdgeS000G013082F00LogH0 := by
  have hBridge1 : q11EdgeS000G013082F00LogY = N3.frac (61315634091) (2260338889643) := rfl
  have hInt2 : (2260338889643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2260338889643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5109131896032550132667449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (61315634091 : Int) * (61315634091 : Int) * (5109131896032550132667449 : Int) = (3759606983981401396281 : Int) * 2260338889643 * 2260338889643 := rfl
  have hBridge6 : (q11EdgeS000G013082F00LogY * q11EdgeS000G013082F00LogY) = N3.frac (3759606983981401396281) (5109131896032550132667449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082F00LogY ^ 2) = (q11EdgeS000G013082F00LogY * q11EdgeS000G013082F00LogY) := pow_two q11EdgeS000G013082F00LogY
  have hBridge8 : (q11EdgeS000G013082F00LogY ^ 2) = N3.frac (3759606983981401396281) (5109131896032550132667449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082F00LogH0 = N3.frac (1340611259073113705387967941776904725730688109720114525552145559028260291381636698811114059459893345529180304559064956596614188) (1340282360350447438551639998584009645300862088012178803611072409836566413153561460538291412792825818028165225902555425787715865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G013082F00LogH1 = N3.frac (262446625991181436154611677837257207118883776809221569502739366471419276836745513646839258789011541249) (786992225464700669827411528174505611954267776504499663938874596181374730206651143354730291363499957155) := rfl
  have hInt19 : (5109131896032550132667449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (786992225464700669827411528174505611954267776504499663938874596181374730206651143354730291363499957155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1340282360350447438551639998584009645300862088012178803611072409836566413153561460538291412792825818028165225902555425787715865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3759606983981401396281 : Int) * (262446625991181436154611677837257207118883776809221569502739366471419276836745513646839258789011541249 : Int) * (1340282360350447438551639998584009645300862088012178803611072409836566413153561460538291412792825818028165225902555425787715865 : Int) = (328898722666266836327943192895080429826021707935721941073149191693878228075238272822646667067527501015078656509530808898323 : Int) * 5109131896032550132667449 * 786992225464700669827411528174505611954267776504499663938874596181374730206651143354730291363499957155 := rfl
  have hBridge23 : ((q11EdgeS000G013082F00LogY ^ 2) * q11EdgeS000G013082F00LogH1) = N3.frac (328898722666266836327943192895080429826021707935721941073149191693878228075238272822646667067527501015078656509530808898323) (1340282360350447438551639998584009645300862088012178803611072409836566413153561460538291412792825818028165225902555425787715865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1340282360350447438551639998584009645300862088012178803611072409836566413153561460538291412792825818028165225902555425787715865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1340282360350447438551639998584009645300862088012178803611072409836566413153561460538291412792825818028165225902555425787715865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1340282360350447438551639998584009645300862088012178803611072409836566413153561460538291412792825818028165225902555425787715865 + (328898722666266836327943192895080429826021707935721941073149191693878228075238272822646667067527501015078656509530808898323 : Int) * 1) * (1340282360350447438551639998584009645300862088012178803611072409836566413153561460538291412792825818028165225902555425787715865 : Int) = (1340611259073113705387967941776904725730688109720114525552145559028260291381636698811114059459893345529180304559064956596614188 : Int) * 1 * 1340282360350447438551639998584009645300862088012178803611072409836566413153561460538291412792825818028165225902555425787715865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G013082F00LogY ^ 2) * q11EdgeS000G013082F00LogH1)) = N3.frac (1340611259073113705387967941776904725730688109720114525552145559028260291381636698811114059459893345529180304559064956596614188) (1340282360350447438551639998584009645300862088012178803611072409836566413153561460538291412792825818028165225902555425787715865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1340282360350447438551639998584009645300862088012178803611072409836566413153561460538291412792825818028165225902555425787715865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1340282360350447438551639998584009645300862088012178803611072409836566413153561460538291412792825818028165225902555425787715865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1340611259073113705387967941776904725730688109720114525552145559028260291381636698811114059459893345529180304559064956596614188 : Int) * 1340282360350447438551639998584009645300862088012178803611072409836566413153561460538291412792825818028165225902555425787715865 = (1340611259073113705387967941776904725730688109720114525552145559028260291381636698811114059459893345529180304559064956596614188 : Int) * 1340282360350447438551639998584009645300862088012178803611072409836566413153561460538291412792825818028165225902555425787715865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G013082F00LogY ^ 2) * q11EdgeS000G013082F00LogH1)) = q11EdgeS000G013082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G013082F00LogY ^ 2) 0 5 q11EdgeS000G013082F00LogH1 q11EdgeS000G013082F00LogH0 q11EdgeS000G013082F00LogH1_exact hBridge32
theorem q11EdgeS000G013082F00LogP0_exact : (q11EdgeS000G013082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G013082F00LogP0 := by
  have hBridge1 : q11EdgeS000G013082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G013082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G013082F00LogP1_exact : (q11EdgeS000G013082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G013082F00LogP1 := by
  have hBridge1 : q11EdgeS000G013082F00LogP1 = N3.frac (3759606983981401396281) (5109131896032550132667449) := rfl
  have hBridge2 : q11EdgeS000G013082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G013082F00LogY = N3.frac (61315634091) (2260338889643) := rfl
  have hInt4 : (2260338889643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2260338889643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5109131896032550132667449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (61315634091 : Int) * (61315634091 : Int) * (5109131896032550132667449 : Int) = (3759606983981401396281 : Int) * 2260338889643 * 2260338889643 := rfl
  have hBridge8 : (q11EdgeS000G013082F00LogY * q11EdgeS000G013082F00LogY) = N3.frac (3759606983981401396281) (5109131896032550132667449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082F00LogY ^ 2) = (q11EdgeS000G013082F00LogY * q11EdgeS000G013082F00LogY) := pow_two q11EdgeS000G013082F00LogY
  have hBridge10 : (q11EdgeS000G013082F00LogY ^ 2) = N3.frac (3759606983981401396281) (5109131896032550132667449) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5109131896032550132667449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5109131896032550132667449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3759606983981401396281 : Int) * (5109131896032550132667449 : Int) = (3759606983981401396281 : Int) * 1 * 5109131896032550132667449 := rfl
  have hBridge15 : (q11EdgeS000G013082F00LogP0 * (q11EdgeS000G013082F00LogY ^ 2)) = N3.frac (3759606983981401396281) (5109131896032550132667449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5109131896032550132667449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5109131896032550132667449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3759606983981401396281 : Int) * 5109131896032550132667449 = (3759606983981401396281 : Int) * 5109131896032550132667449 := rfl
  have hBridge19 : (q11EdgeS000G013082F00LogP0 * (q11EdgeS000G013082F00LogY ^ 2)) = q11EdgeS000G013082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082F00LogY ^ 2) 0 q11EdgeS000G013082F00LogP0 q11EdgeS000G013082F00LogP1 q11EdgeS000G013082F00LogP0_exact hBridge19
theorem q11EdgeS000G013082F00LogP2_exact : (q11EdgeS000G013082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G013082F00LogP2 := by
  have hBridge1 : q11EdgeS000G013082F00LogP2 = N3.frac (14134644674001729375131144361068296400630961) (26103228731057160658061650004843276530552024167601) := rfl
  have hBridge2 : q11EdgeS000G013082F00LogP1 = N3.frac (3759606983981401396281) (5109131896032550132667449) := rfl
  have hBridge3 : q11EdgeS000G013082F00LogY = N3.frac (61315634091) (2260338889643) := rfl
  have hInt4 : (2260338889643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2260338889643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5109131896032550132667449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (61315634091 : Int) * (61315634091 : Int) * (5109131896032550132667449 : Int) = (3759606983981401396281 : Int) * 2260338889643 * 2260338889643 := rfl
  have hBridge8 : (q11EdgeS000G013082F00LogY * q11EdgeS000G013082F00LogY) = N3.frac (3759606983981401396281) (5109131896032550132667449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082F00LogY ^ 2) = (q11EdgeS000G013082F00LogY * q11EdgeS000G013082F00LogY) := pow_two q11EdgeS000G013082F00LogY
  have hBridge10 : (q11EdgeS000G013082F00LogY ^ 2) = N3.frac (3759606983981401396281) (5109131896032550132667449) := hBridge9.trans hBridge8
  have hInt11 : (5109131896032550132667449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5109131896032550132667449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (26103228731057160658061650004843276530552024167601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3759606983981401396281 : Int) * (3759606983981401396281 : Int) * (26103228731057160658061650004843276530552024167601 : Int) = (14134644674001729375131144361068296400630961 : Int) * 5109131896032550132667449 * 5109131896032550132667449 := rfl
  have hBridge15 : (q11EdgeS000G013082F00LogP1 * (q11EdgeS000G013082F00LogY ^ 2)) = N3.frac (14134644674001729375131144361068296400630961) (26103228731057160658061650004843276530552024167601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (26103228731057160658061650004843276530552024167601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (26103228731057160658061650004843276530552024167601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14134644674001729375131144361068296400630961 : Int) * 26103228731057160658061650004843276530552024167601 = (14134644674001729375131144361068296400630961 : Int) * 26103228731057160658061650004843276530552024167601 := rfl
  have hBridge19 : (q11EdgeS000G013082F00LogP1 * (q11EdgeS000G013082F00LogY ^ 2)) = q11EdgeS000G013082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082F00LogY ^ 2) 1 q11EdgeS000G013082F00LogP1 q11EdgeS000G013082F00LogP2 q11EdgeS000G013082F00LogP1_exact hBridge19
theorem q11EdgeS000G013082F00LogP3_exact : (q11EdgeS000G013082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G013082F00LogP3 := by
  have hBridge1 : q11EdgeS000G013082F00LogP3 = N3.frac (53140708832472420331820374149215839201167732285981854694798856041) (133364838499277408875543802566413822999249604686517729398059020651973119849) := rfl
  have hBridge2 : q11EdgeS000G013082F00LogP2 = N3.frac (14134644674001729375131144361068296400630961) (26103228731057160658061650004843276530552024167601) := rfl
  have hBridge3 : q11EdgeS000G013082F00LogY = N3.frac (61315634091) (2260338889643) := rfl
  have hInt4 : (2260338889643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2260338889643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5109131896032550132667449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (61315634091 : Int) * (61315634091 : Int) * (5109131896032550132667449 : Int) = (3759606983981401396281 : Int) * 2260338889643 * 2260338889643 := rfl
  have hBridge8 : (q11EdgeS000G013082F00LogY * q11EdgeS000G013082F00LogY) = N3.frac (3759606983981401396281) (5109131896032550132667449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082F00LogY ^ 2) = (q11EdgeS000G013082F00LogY * q11EdgeS000G013082F00LogY) := pow_two q11EdgeS000G013082F00LogY
  have hBridge10 : (q11EdgeS000G013082F00LogY ^ 2) = N3.frac (3759606983981401396281) (5109131896032550132667449) := hBridge9.trans hBridge8
  have hInt11 : (26103228731057160658061650004843276530552024167601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5109131896032550132667449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (133364838499277408875543802566413822999249604686517729398059020651973119849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14134644674001729375131144361068296400630961 : Int) * (3759606983981401396281 : Int) * (133364838499277408875543802566413822999249604686517729398059020651973119849 : Int) = (53140708832472420331820374149215839201167732285981854694798856041 : Int) * 26103228731057160658061650004843276530552024167601 * 5109131896032550132667449 := rfl
  have hBridge15 : (q11EdgeS000G013082F00LogP2 * (q11EdgeS000G013082F00LogY ^ 2)) = N3.frac (53140708832472420331820374149215839201167732285981854694798856041) (133364838499277408875543802566413822999249604686517729398059020651973119849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (133364838499277408875543802566413822999249604686517729398059020651973119849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (133364838499277408875543802566413822999249604686517729398059020651973119849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (53140708832472420331820374149215839201167732285981854694798856041 : Int) * 133364838499277408875543802566413822999249604686517729398059020651973119849 = (53140708832472420331820374149215839201167732285981854694798856041 : Int) * 133364838499277408875543802566413822999249604686517729398059020651973119849 := rfl
  have hBridge19 : (q11EdgeS000G013082F00LogP2 * (q11EdgeS000G013082F00LogY ^ 2)) = q11EdgeS000G013082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082F00LogY ^ 2) 2 q11EdgeS000G013082F00LogP2 q11EdgeS000G013082F00LogP3 q11EdgeS000G013082F00LogP2_exact hBridge19
theorem q11EdgeS000G013082F00LogP4_exact : (q11EdgeS000G013082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G013082F00LogP4 := by
  have hBridge1 : q11EdgeS000G013082F00LogP4 = N3.frac (199788180060285454481973558380136601559439610089919122033002109152660986730078911783521) (681378550185888025824598725692212651042656083553679362717640343014177255590174150090675576938095201) := rfl
  have hBridge2 : q11EdgeS000G013082F00LogP3 = N3.frac (53140708832472420331820374149215839201167732285981854694798856041) (133364838499277408875543802566413822999249604686517729398059020651973119849) := rfl
  have hBridge3 : q11EdgeS000G013082F00LogY = N3.frac (61315634091) (2260338889643) := rfl
  have hInt4 : (2260338889643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2260338889643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5109131896032550132667449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (61315634091 : Int) * (61315634091 : Int) * (5109131896032550132667449 : Int) = (3759606983981401396281 : Int) * 2260338889643 * 2260338889643 := rfl
  have hBridge8 : (q11EdgeS000G013082F00LogY * q11EdgeS000G013082F00LogY) = N3.frac (3759606983981401396281) (5109131896032550132667449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082F00LogY ^ 2) = (q11EdgeS000G013082F00LogY * q11EdgeS000G013082F00LogY) := pow_two q11EdgeS000G013082F00LogY
  have hBridge10 : (q11EdgeS000G013082F00LogY ^ 2) = N3.frac (3759606983981401396281) (5109131896032550132667449) := hBridge9.trans hBridge8
  have hInt11 : (133364838499277408875543802566413822999249604686517729398059020651973119849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5109131896032550132667449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (681378550185888025824598725692212651042656083553679362717640343014177255590174150090675576938095201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (53140708832472420331820374149215839201167732285981854694798856041 : Int) * (3759606983981401396281 : Int) * (681378550185888025824598725692212651042656083553679362717640343014177255590174150090675576938095201 : Int) = (199788180060285454481973558380136601559439610089919122033002109152660986730078911783521 : Int) * 133364838499277408875543802566413822999249604686517729398059020651973119849 * 5109131896032550132667449 := rfl
  have hBridge15 : (q11EdgeS000G013082F00LogP3 * (q11EdgeS000G013082F00LogY ^ 2)) = N3.frac (199788180060285454481973558380136601559439610089919122033002109152660986730078911783521) (681378550185888025824598725692212651042656083553679362717640343014177255590174150090675576938095201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (681378550185888025824598725692212651042656083553679362717640343014177255590174150090675576938095201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (681378550185888025824598725692212651042656083553679362717640343014177255590174150090675576938095201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (199788180060285454481973558380136601559439610089919122033002109152660986730078911783521 : Int) * 681378550185888025824598725692212651042656083553679362717640343014177255590174150090675576938095201 = (199788180060285454481973558380136601559439610089919122033002109152660986730078911783521 : Int) * 681378550185888025824598725692212651042656083553679362717640343014177255590174150090675576938095201 := rfl
  have hBridge19 : (q11EdgeS000G013082F00LogP3 * (q11EdgeS000G013082F00LogY ^ 2)) = q11EdgeS000G013082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082F00LogY ^ 2) 3 q11EdgeS000G013082F00LogP3 q11EdgeS000G013082F00LogP4 q11EdgeS000G013082F00LogP3_exact hBridge19
theorem q11EdgeS000G013082F00LogP5_exact : (q11EdgeS000G013082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G013082F00LogP5 := by
  have hBridge1 : q11EdgeS000G013082F00LogP5 = N3.frac (751125037071582954515360425491363255455545977006805384458648728349622360026714475045901192412803533406485401) (3481252884027136204030233762555869208573667761070594295093694571004068605593666131268289383877469657216013573772871235812249) := rfl
  have hBridge2 : q11EdgeS000G013082F00LogP4 = N3.frac (199788180060285454481973558380136601559439610089919122033002109152660986730078911783521) (681378550185888025824598725692212651042656083553679362717640343014177255590174150090675576938095201) := rfl
  have hBridge3 : q11EdgeS000G013082F00LogY = N3.frac (61315634091) (2260338889643) := rfl
  have hInt4 : (2260338889643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2260338889643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5109131896032550132667449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (61315634091 : Int) * (61315634091 : Int) * (5109131896032550132667449 : Int) = (3759606983981401396281 : Int) * 2260338889643 * 2260338889643 := rfl
  have hBridge8 : (q11EdgeS000G013082F00LogY * q11EdgeS000G013082F00LogY) = N3.frac (3759606983981401396281) (5109131896032550132667449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082F00LogY ^ 2) = (q11EdgeS000G013082F00LogY * q11EdgeS000G013082F00LogY) := pow_two q11EdgeS000G013082F00LogY
  have hBridge10 : (q11EdgeS000G013082F00LogY ^ 2) = N3.frac (3759606983981401396281) (5109131896032550132667449) := hBridge9.trans hBridge8
  have hInt11 : (681378550185888025824598725692212651042656083553679362717640343014177255590174150090675576938095201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5109131896032550132667449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3481252884027136204030233762555869208573667761070594295093694571004068605593666131268289383877469657216013573772871235812249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (199788180060285454481973558380136601559439610089919122033002109152660986730078911783521 : Int) * (3759606983981401396281 : Int) * (3481252884027136204030233762555869208573667761070594295093694571004068605593666131268289383877469657216013573772871235812249 : Int) = (751125037071582954515360425491363255455545977006805384458648728349622360026714475045901192412803533406485401 : Int) * 681378550185888025824598725692212651042656083553679362717640343014177255590174150090675576938095201 * 5109131896032550132667449 := rfl
  have hBridge15 : (q11EdgeS000G013082F00LogP4 * (q11EdgeS000G013082F00LogY ^ 2)) = N3.frac (751125037071582954515360425491363255455545977006805384458648728349622360026714475045901192412803533406485401) (3481252884027136204030233762555869208573667761070594295093694571004068605593666131268289383877469657216013573772871235812249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3481252884027136204030233762555869208573667761070594295093694571004068605593666131268289383877469657216013573772871235812249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3481252884027136204030233762555869208573667761070594295093694571004068605593666131268289383877469657216013573772871235812249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (751125037071582954515360425491363255455545977006805384458648728349622360026714475045901192412803533406485401 : Int) * 3481252884027136204030233762555869208573667761070594295093694571004068605593666131268289383877469657216013573772871235812249 = (751125037071582954515360425491363255455545977006805384458648728349622360026714475045901192412803533406485401 : Int) * 3481252884027136204030233762555869208573667761070594295093694571004068605593666131268289383877469657216013573772871235812249 := rfl
  have hBridge19 : (q11EdgeS000G013082F00LogP4 * (q11EdgeS000G013082F00LogY ^ 2)) = q11EdgeS000G013082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082F00LogY ^ 2) 4 q11EdgeS000G013082F00LogP4 q11EdgeS000G013082F00LogP5 q11EdgeS000G013082F00LogP4_exact hBridge19
theorem q11EdgeS000G013082F00LogP6_exact : (q11EdgeS000G013082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G013082F00LogP6 := by
  have hBridge1 : q11EdgeS000G013082F00LogP6 = N3.frac (2823934935217612306823389835347474536639477665642593474492406559194257169478200259799025434794164144601984522114010383882242193681) (17786180147938345752771253795824472928733828318490641185479109520281477460930700800208964582198167393962820301879934729968568573939924965638517782801) := rfl
  have hBridge2 : q11EdgeS000G013082F00LogP5 = N3.frac (751125037071582954515360425491363255455545977006805384458648728349622360026714475045901192412803533406485401) (3481252884027136204030233762555869208573667761070594295093694571004068605593666131268289383877469657216013573772871235812249) := rfl
  have hBridge3 : q11EdgeS000G013082F00LogY = N3.frac (61315634091) (2260338889643) := rfl
  have hInt4 : (2260338889643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2260338889643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5109131896032550132667449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (61315634091 : Int) * (61315634091 : Int) * (5109131896032550132667449 : Int) = (3759606983981401396281 : Int) * 2260338889643 * 2260338889643 := rfl
  have hBridge8 : (q11EdgeS000G013082F00LogY * q11EdgeS000G013082F00LogY) = N3.frac (3759606983981401396281) (5109131896032550132667449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082F00LogY ^ 2) = (q11EdgeS000G013082F00LogY * q11EdgeS000G013082F00LogY) := pow_two q11EdgeS000G013082F00LogY
  have hBridge10 : (q11EdgeS000G013082F00LogY ^ 2) = N3.frac (3759606983981401396281) (5109131896032550132667449) := hBridge9.trans hBridge8
  have hInt11 : (3481252884027136204030233762555869208573667761070594295093694571004068605593666131268289383877469657216013573772871235812249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5109131896032550132667449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (17786180147938345752771253795824472928733828318490641185479109520281477460930700800208964582198167393962820301879934729968568573939924965638517782801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (751125037071582954515360425491363255455545977006805384458648728349622360026714475045901192412803533406485401 : Int) * (3759606983981401396281 : Int) * (17786180147938345752771253795824472928733828318490641185479109520281477460930700800208964582198167393962820301879934729968568573939924965638517782801 : Int) = (2823934935217612306823389835347474536639477665642593474492406559194257169478200259799025434794164144601984522114010383882242193681 : Int) * 3481252884027136204030233762555869208573667761070594295093694571004068605593666131268289383877469657216013573772871235812249 * 5109131896032550132667449 := rfl
  have hBridge15 : (q11EdgeS000G013082F00LogP5 * (q11EdgeS000G013082F00LogY ^ 2)) = N3.frac (2823934935217612306823389835347474536639477665642593474492406559194257169478200259799025434794164144601984522114010383882242193681) (17786180147938345752771253795824472928733828318490641185479109520281477460930700800208964582198167393962820301879934729968568573939924965638517782801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17786180147938345752771253795824472928733828318490641185479109520281477460930700800208964582198167393962820301879934729968568573939924965638517782801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (17786180147938345752771253795824472928733828318490641185479109520281477460930700800208964582198167393962820301879934729968568573939924965638517782801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2823934935217612306823389835347474536639477665642593474492406559194257169478200259799025434794164144601984522114010383882242193681 : Int) * 17786180147938345752771253795824472928733828318490641185479109520281477460930700800208964582198167393962820301879934729968568573939924965638517782801 = (2823934935217612306823389835347474536639477665642593474492406559194257169478200259799025434794164144601984522114010383882242193681 : Int) * 17786180147938345752771253795824472928733828318490641185479109520281477460930700800208964582198167393962820301879934729968568573939924965638517782801 := rfl
  have hBridge19 : (q11EdgeS000G013082F00LogP5 * (q11EdgeS000G013082F00LogY ^ 2)) = q11EdgeS000G013082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082F00LogY ^ 2) 5 q11EdgeS000G013082F00LogP5 q11EdgeS000G013082F00LogP6 q11EdgeS000G013082F00LogP5_exact hBridge19
def q11EdgeS000G013082F00LogPositive : QI := ⟨((586509283335 : Rat) / 274877906944), ((2346037133341 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G013082F00LogPositive_exact : logPos q11EdgeS000G013082F00LogArgument q11EdgeS000G013082F00LogK = q11EdgeS000G013082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G013082F00LogArgument q11EdgeS000G013082F00LogK q11EdgeS000G013082F00LogDown q11EdgeS000G013082F00LogUp q11EdgeS000G013082F00LogY q11EdgeS000G013082F00LogH0 q11EdgeS000G013082F00LogP6 q11EdgeS000G013082F00LogPositive
    q11EdgeS000G013082F00LogDown_exact q11EdgeS000G013082F00LogUp_exact q11EdgeS000G013082F00LogY_exact q11EdgeS000G013082F00LogH0_exact q11EdgeS000G013082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G013082F00LogDown = N3.frac (1160827261867) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G013082F00LogUp = N3.frac (290206815467) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G013082F00LogY = N3.frac (61315634091) (2260338889643) := rfl
  have hBridge7 : q11EdgeS000G013082F00LogH0 = N3.frac (1340611259073113705387967941776904725730688109720114525552145559028260291381636698811114059459893345529180304559064956596614188) (1340282360350447438551639998584009645300862088012178803611072409836566413153561460538291412792825818028165225902555425787715865) := rfl
  have hBridge8 : q11EdgeS000G013082F00LogP6 = N3.frac (2823934935217612306823389835347474536639477665642593474492406559194257169478200259799025434794164144601984522114010383882242193681) (17786180147938345752771253795824472928733828318490641185479109520281477460930700800208964582198167393962820301879934729968568573939924965638517782801) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1160827261867 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1160827261866 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G013082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2260338889643 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2260338889642 rfl
  have hInt15 : (0 : Int) * 2260338889643 ≤ (61315634091 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 61315634091 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G013082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2260338889643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1340282360350447438551639998584009645300862088012178803611072409836566413153561460538291412792825818028165225902555425787715865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3029492342202629571614047426516046453914152884688122778015431569670456757407148301764078973076497675118086158417126393641270766923275286195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (61315634091 : Int) * (1340611259073113705387967941776904725730688109720114525552145559028260291381636698811114059459893345529180304559064956596614188 : Int) * (3029492342202629571614047426516046453914152884688122778015431569670456757407148301764078973076497675118086158417126393641270766923275286195 : Int) = (82200429419601843775605817512031082517471584745243002671369426837347449554661476660999444393908437464353050317507565975778792240907083108 : Int) * 2260338889643 * 1340282360350447438551639998584009645300862088012178803611072409836566413153561460538291412792825818028165225902555425787715865 := rfl
  have hBridge21 : (q11EdgeS000G013082F00LogY * q11EdgeS000G013082F00LogH0) = N3.frac (82200429419601843775605817512031082517471584745243002671369426837347449554661476660999444393908437464353050317507565975778792240907083108) (3029492342202629571614047426516046453914152884688122778015431569670456757407148301764078973076497675118086158417126393641270766923275286195) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (3029492342202629571614047426516046453914152884688122778015431569670456757407148301764078973076497675118086158417126393641270766923275286195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3029492342202629571614047426516046453914152884688122778015431569670456757407148301764078973076497675118086158417126393641270766923275286195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (82200429419601843775605817512031082517471584745243002671369426837347449554661476660999444393908437464353050317507565975778792240907083108 : Int) * (3029492342202629571614047426516046453914152884688122778015431569670456757407148301764078973076497675118086158417126393641270766923275286195 : Int) = (164400858839203687551211635024062165034943169490486005342738853674694899109322953321998888787816874928706100635015131951557584481814166216 : Int) * 1 * 3029492342202629571614047426516046453914152884688122778015431569670456757407148301764078973076497675118086158417126393641270766923275286195 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G013082F00LogY * q11EdgeS000G013082F00LogH0)) = N3.frac (164400858839203687551211635024062165034943169490486005342738853674694899109322953321998888787816874928706100635015131951557584481814166216) (3029492342202629571614047426516046453914152884688122778015431569670456757407148301764078973076497675118086158417126393641270766923275286195) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2260338889643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (17786180147938345752771253795824472928733828318490641185479109520281477460930700800208964582198167393962820301879934729968568573939924965638517782801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (40202794686581329914441200795022838169459933771309725662872975628045425152859631160114182586100519091459368182776029733038467326709473942618102213688722582430043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (61315634091 : Int) * (2823934935217612306823389835347474536639477665642593474492406559194257169478200259799025434794164144601984522114010383882242193681 : Int) * (40202794686581329914441200795022838169459933771309725662872975628045425152859631160114182586100519091459368182776029733038467326709473942618102213688722582430043 : Int) = (173151361184594905663881393704414486529525985331908103866240742541563404392278700531058180758241148592607295790388158482698006380385348378971 : Int) * 2260338889643 * 17786180147938345752771253795824472928733828318490641185479109520281477460930700800208964582198167393962820301879934729968568573939924965638517782801 := rfl
  have hBridge31 : (q11EdgeS000G013082F00LogY * q11EdgeS000G013082F00LogP6) = N3.frac (173151361184594905663881393704414486529525985331908103866240742541563404392278700531058180758241148592607295790388158482698006380385348378971) (40202794686581329914441200795022838169459933771309725662872975628045425152859631160114182586100519091459368182776029733038467326709473942618102213688722582430043) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2260338889643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2260338889643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5109131896032550132667449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (61315634091 : Int) * (61315634091 : Int) * (5109131896032550132667449 : Int) = (3759606983981401396281 : Int) * 2260338889643 * 2260338889643 := rfl
  have hBridge36 : (q11EdgeS000G013082F00LogY * q11EdgeS000G013082F00LogY) = N3.frac (3759606983981401396281) (5109131896032550132667449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G013082F00LogY ^ 2) = (q11EdgeS000G013082F00LogY * q11EdgeS000G013082F00LogY) := pow_two q11EdgeS000G013082F00LogY
  have hBridge38 : (q11EdgeS000G013082F00LogY ^ 2) = N3.frac (3759606983981401396281) (5109131896032550132667449) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5109131896032550132667449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5109131896032550132667449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5109131896032550132667449 - (3759606983981401396281 : Int) * 1) * (5109131896032550132667449 : Int) = (5105372289048568731271168 : Int) * 1 * 5109131896032550132667449 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G013082F00LogY ^ 2)) = N3.frac (5105372289048568731271168) (5109131896032550132667449) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (40202794686581329914441200795022838169459933771309725662872975628045425152859631160114182586100519091459368182776029733038467326709473942618102213688722582430043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5109131896032550132667449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (40173211048743243733264414485905345300273168473644982108244070684952820463543821171744875496338691624726421560710141907885858610928014949470840562842087484030976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5105372289048568731271168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (173151361184594905663881393704414486529525985331908103866240742541563404392278700531058180758241148592607295790388158482698006380385348378971 : Int) * 5109131896032550132667449 * (40173211048743243733264414485905345300273168473644982108244070684952820463543821171744875496338691624726421560710141907885858610928014949470840562842087484030976 : Int) = (173151361184594905663881393704414486529525985331908103866240742541563404392278700531058180758241148592607295790388158482698006380385348378971 : Int) * 40202794686581329914441200795022838169459933771309725662872975628045425152859631160114182586100519091459368182776029733038467326709473942618102213688722582430043 * (5105372289048568731271168 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G013082F00LogY * q11EdgeS000G013082F00LogP6) / ((1 : Rat) - (q11EdgeS000G013082F00LogY ^ 2))) = N3.frac (173151361184594905663881393704414486529525985331908103866240742541563404392278700531058180758241148592607295790388158482698006380385348378971) (40173211048743243733264414485905345300273168473644982108244070684952820463543821171744875496338691624726421560710141907885858610928014949470840562842087484030976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (40173211048743243733264414485905345300273168473644982108244070684952820463543821171744875496338691624726421560710141907885858610928014949470840562842087484030976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (20086605524371621866632207242952672650136584236822491054122035342476410231771910585872437748169345812363210780355070953942929305464007474735420281421043742015488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (173151361184594905663881393704414486529525985331908103866240742541563404392278700531058180758241148592607295790388158482698006380385348378971 : Int) * (20086605524371621866632207242952672650136584236822491054122035342476410231771910585872437748169345812363210780355070953942929305464007474735420281421043742015488 : Int) = (173151361184594905663881393704414486529525985331908103866240742541563404392278700531058180758241148592607295790388158482698006380385348378971 : Int) * 1 * 40173211048743243733264414485905345300273168473644982108244070684952820463543821171744875496338691624726421560710141907885858610928014949470840562842087484030976 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G013082F00LogY * q11EdgeS000G013082F00LogP6) / ((1 : Rat) - (q11EdgeS000G013082F00LogY ^ 2)))) = N3.frac (173151361184594905663881393704414486529525985331908103866240742541563404392278700531058180758241148592607295790388158482698006380385348378971) (20086605524371621866632207242952672650136584236822491054122035342476410231771910585872437748169345812363210780355070953942929305464007474735420281421043742015488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS000G013082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS000G013082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G013082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G013082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((290206815467 : Int) * 1099511627776 - (1160827261867 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS000G013082F00LogUp - q11EdgeS000G013082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1160827261867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1160827261867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1160827261867 : Int) = (1 : Int) * 1099511627776 * (1160827261867 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G013082F00LogUp - q11EdgeS000G013082F00LogDown) / q11EdgeS000G013082F00LogDown) = N3.frac (1) (1160827261867) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (3029492342202629571614047426516046453914152884688122778015431569670456757407148301764078973076497675118086158417126393641270766923275286195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (20086605524371621866632207242952672650136584236822491054122035342476410231771910585872437748169345812363210780355070953942929305464007474735420281421043742015488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1104763303840439202664771398362396995757512133025237007976711943836202562747455082222984076149314019679976592919528902466861111800520411110448115478157405810851840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((164400858839203687551211635024062165034943169490486005342738853674694899109322953321998888787816874928706100635015131951557584481814166216 : Int) * 20086605524371621866632207242952672650136584236822491054122035342476410231771910585872437748169345812363210780355070953942929305464007474735420281421043742015488 - (173151361184594905663881393704414486529525985331908103866240742541563404392278700531058180758241148592607295790388158482698006380385348378971 : Int) * 3029492342202629571614047426516046453914152884688122778015431569670456757407148301764078973076497675118086158417126393641270766923275286195) * (1104763303840439202664771398362396995757512133025237007976711943836202562747455082222984076149314019679976592919528902466861111800520411110448115478157405810851840 : Int) = (59951970643818282446496722139905912885213979394373071125632583817571148124966945944281593716982648691209597583849540747522951390308005376276849800771575533475187 : Int) * 3029492342202629571614047426516046453914152884688122778015431569670456757407148301764078973076497675118086158417126393641270766923275286195 * 20086605524371621866632207242952672650136584236822491054122035342476410231771910585872437748169345812363210780355070953942929305464007474735420281421043742015488 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G013082F00LogY * q11EdgeS000G013082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G013082F00LogY * q11EdgeS000G013082F00LogP6) / ((1 : Rat) - (q11EdgeS000G013082F00LogY ^ 2))))) = N3.frac (59951970643818282446496722139905912885213979394373071125632583817571148124966945944281593716982648691209597583849540747522951390308005376276849800771575533475187) (1104763303840439202664771398362396995757512133025237007976711943836202562747455082222984076149314019679976592919528902466861111800520411110448115478157405810851840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G013082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1104763303840439202664771398362396995757512133025237007976711943836202562747455082222984076149314019679976592919528902466861111800520411110448115478157405810851840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (105358438858074112192608966671218585563422406485103321836157984145756012224908359739588172545367624252317103664353265997587310009052315817875682399574032384000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((59951970643818282446496722139905912885213979394373071125632583817571148124966945944281593716982648691209597583849540747522951390308005376276849800771575533475187 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 1104763303840439202664771398362396995757512133025237007976711943836202562747455082222984076149314019679976592919528902466861111800520411110448115478157405810851840) * (105358438858074112192608966671218585563422406485103321836157984145756012224908359739588172545367624252317103664353265997587310009052315817875682399574032384000000000000000000000 : Int) = (224804179990109461051611595506522061784687131359362685846763873534064818622723339375935221229015679153786184029997766465439949865335199486250046146713332327272612799338913152259 : Int) * 1104763303840439202664771398362396995757512133025237007976711943836202562747455082222984076149314019679976592919528902466861111800520411110448115478157405810851840 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G013082F00LogY * q11EdgeS000G013082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G013082F00LogY * q11EdgeS000G013082F00LogP6) / ((1 : Rat) - (q11EdgeS000G013082F00LogY ^ 2))))) + ((q11EdgeS000G013082F00LogK : Rat) * L2.lo)) = N3.frac (224804179990109461051611595506522061784687131359362685846763873534064818622723339375935221229015679153786184029997766465439949865335199486250046146713332327272612799338913152259) (105358438858074112192608966671218585563422406485103321836157984145756012224908359739588172545367624252317103664353265997587310009052315817875682399574032384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (3029492342202629571614047426516046453914152884688122778015431569670456757407148301764078973076497675118086158417126393641270766923275286195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (20086605524371621866632207242952672650136584236822491054122035342476410231771910585872437748169345812363210780355070953942929305464007474735420281421043742015488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1104763303840439202664771398362396995757512133025237007976711943836202562747455082222984076149314019679976592919528902466861111800520411110448115478157405810851840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((164400858839203687551211635024062165034943169490486005342738853674694899109322953321998888787816874928706100635015131951557584481814166216 : Int) * 20086605524371621866632207242952672650136584236822491054122035342476410231771910585872437748169345812363210780355070953942929305464007474735420281421043742015488 + (173151361184594905663881393704414486529525985331908103866240742541563404392278700531058180758241148592607295790388158482698006380385348378971 : Int) * 3029492342202629571614047426516046453914152884688122778015431569670456757407148301764078973076497675118086158417126393641270766923275286195) * (1104763303840439202664771398362396995757512133025237007976711943836202562747455082222984076149314019679976592919528902466861111800520411110448115478157405810851840 : Int) = (59951970643818282465543371870211352508240932701858664643880442204081039550253427623853568200133305749625997467256067092709753927250702809373630502613963855161997 : Int) * 3029492342202629571614047426516046453914152884688122778015431569670456757407148301764078973076497675118086158417126393641270766923275286195 * 20086605524371621866632207242952672650136584236822491054122035342476410231771910585872437748169345812363210780355070953942929305464007474735420281421043742015488 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G013082F00LogY * q11EdgeS000G013082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G013082F00LogY * q11EdgeS000G013082F00LogP6) / ((1 : Rat) - (q11EdgeS000G013082F00LogY ^ 2))))) = N3.frac (59951970643818282465543371870211352508240932701858664643880442204081039550253427623853568200133305749625997467256067092709753927250702809373630502613963855161997) (1104763303840439202664771398362396995757512133025237007976711943836202562747455082222984076149314019679976592919528902466861111800520411110448115478157405810851840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1104763303840439202664771398362396995757512133025237007976711943836202562747455082222984076149314019679976592919528902466861111800520411110448115478157405810851840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1160827261867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1997763659747629661238284626333448455257707292993195312796947457208322898277495627889663790505088643182597817214337979144414307053382298572238906832111041249280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((59951970643818282465543371870211352508240932701858664643880442204081039550253427623853568200133305749625997467256067092709753927250702809373630502613963855161997 : Int) * 1160827261867 + (1 : Int) * 1104763303840439202664771398362396995757512133025237007976711943836202562747455082222984076149314019679976592919528902466861111800520411110448115478157405810851840) * (1997763659747629661238284626333448455257707292993195312796947457208322898277495627889663790505088643182597817214337979144414307053382298572238906832111041249280 : Int) = (108412243480596719548391599900414698335520323656746323460805534288831376232447687597376203087014945310102684356876466726707914228905350550018435065034611317189 : Int) * 1104763303840439202664771398362396995757512133025237007976711943836202562747455082222984076149314019679976592919528902466861111800520411110448115478157405810851840 * 1160827261867 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G013082F00LogY * q11EdgeS000G013082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G013082F00LogY * q11EdgeS000G013082F00LogP6) / ((1 : Rat) - (q11EdgeS000G013082F00LogY ^ 2))))) + ((q11EdgeS000G013082F00LogUp - q11EdgeS000G013082F00LogDown) / q11EdgeS000G013082F00LogDown)) = N3.frac (108412243480596719548391599900414698335520323656746323460805534288831376232447687597376203087014945310102684356876466726707914228905350550018435065034611317189) (1997763659747629661238284626333448455257707292993195312796947457208322898277495627889663790505088643182597817214337979144414307053382298572238906832111041249280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G013082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1997763659747629661238284626333448455257707292993195312796947457208322898277495627889663790505088643182597817214337979144414307053382298572238906832111041249280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (190521589255106893657520735390992017293711404132194072036452050896484651401280939854589823771008362119922429772790716089669638352716665131782427485667328000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((108412243480596719548391599900414698335520323656746323460805534288831376232447687597376203087014945310102684356876466726707914228905350550018435065034611317189 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 1997763659747629661238284626333448455257707292993195312796947457208322898277495627889663790505088643182597817214337979144414307053382298572238906832111041249280) * (190521589255106893657520735390992017293711404132194072036452050896484651401280939854589823771008362119922429772790716089669638352716665131782427485667328000000000000000000000 : Int) = (406517504503074543520705812225723526573823374961322852281295915640160804885966738002974139351998691171772209455193570829263529106156082144736417940935634547898178158053088437 : Int) * 1997763659747629661238284626333448455257707292993195312796947457208322898277495627889663790505088643182597817214337979144414307053382298572238906832111041249280 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G013082F00LogY * q11EdgeS000G013082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G013082F00LogY * q11EdgeS000G013082F00LogP6) / ((1 : Rat) - (q11EdgeS000G013082F00LogY ^ 2))))) + ((q11EdgeS000G013082F00LogUp - q11EdgeS000G013082F00LogDown) / q11EdgeS000G013082F00LogDown)) + ((q11EdgeS000G013082F00LogK : Rat) * L2.hi)) = N3.frac (406517504503074543520705812225723526573823374961322852281295915640160804885966738002974139351998691171772209455193570829263529106156082144736417940935634547898178158053088437) (190521589255106893657520735390992017293711404132194072036452050896484651401280939854589823771008362119922429772790716089669638352716665131782427485667328000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (105358438858074112192608966671218585563422406485103321836157984145756012224908359739588172545367624252317103664353265997587310009052315817875682399574032384000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2346037133340 : Int) * 105358438858074112192608966671218585563422406485103321836157984145756012224908359739588172545367624252317103664353265997587310009052315817875682399574032384000000000000000000000 ≤ (224804179990109461051611595506522061784687131359362685846763873534064818622723339375935221229015679153786184029997766465439949865335199486250046146713332327272612799338913152259 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 287819661656018567306617595980161976779759119161206688010862570733671676105865342148371253318702911394114013957194415552731539063703734937168337066774945700456738988421545984 rfl
  have hInt114 : (224804179990109461051611595506522061784687131359362685846763873534064818622723339375935221229015679153786184029997766465439949865335199486250046146713332327272612799338913152259 : Int) * 1099511627776 < ((2346037133340 : Int)+1) * 105358438858074112192608966671218585563422406485103321836157984145756012224908359739588172545367624252317103664353265997587310009052315817875682399574032384000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 105070619196418093625302349075238423586642647365942115148147121575022340548802494397439801292048921340922989650396071582034578469988612082938514062507257438299543261011578454015 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G013082F00LogY * q11EdgeS000G013082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G013082F00LogY * q11EdgeS000G013082F00LogP6) / ((1 : Rat) - (q11EdgeS000G013082F00LogY ^ 2))))) + ((q11EdgeS000G013082F00LogK : Rat) * L2.lo))) = N3.frac (2346037133340) 1099511627776 := root129_rdn_cert (2346037133340 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (190521589255106893657520735390992017293711404132194072036452050896484651401280939854589823771008362119922429772790716089669638352716665131782427485667328000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2346037133341 : Int)-1) * 190521589255106893657520735390992017293711404132194072036452050896484651401280939854589823771008362119922429772790716089669638352716665131782427485667328000000000000000000000 < (406517504503074543520705812225723526573823374961322852281295915640160804885966738002974139351998691171772209455193570829263529106156082144736417940935634547898178158053088437 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 180978591557227772437879931961323876083279189135441774700955001793272020600148886876492300305320393434502092879120314138103314270328617644187648185472186065800670389953626111 rfl
  have hInt118 : (406517504503074543520705812225723526573823374961322852281295915640160804885966738002974139351998691171772209455193570829263529106156082144736417940935634547898178158053088437 : Int) * 1099511627776 ≤ (2346037133341 : Int) * 190521589255106893657520735390992017293711404132194072036452050896484651401280939854589823771008362119922429772790716089669638352716665131782427485667328000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9542997697879121219640803429668141210432214996752297335497049103212630801132052978097523465687968685420336893670401951566324082388047487594779300195141934199329610046373888 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G013082F00LogY * q11EdgeS000G013082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G013082F00LogY * q11EdgeS000G013082F00LogP6) / ((1 : Rat) - (q11EdgeS000G013082F00LogY ^ 2))))) + ((q11EdgeS000G013082F00LogUp - q11EdgeS000G013082F00LogDown) / q11EdgeS000G013082F00LogDown)) + ((q11EdgeS000G013082F00LogK : Rat) * L2.hi))) = N3.frac (2346037133341) 1099511627776 := root129_rup_cert (2346037133341 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G013082F00LogPositive.lo = N3.frac (586509283335) (274877906944) := rfl
  have hBridge121 : q11EdgeS000G013082F00LogPositive.hi = N3.frac (2346037133341) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2346037133340 : Int) * 274877906944 = (586509283335 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G013082F00LogY * q11EdgeS000G013082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G013082F00LogY * q11EdgeS000G013082F00LogP6) / ((1 : Rat) - (q11EdgeS000G013082F00LogY ^ 2))))) + ((q11EdgeS000G013082F00LogK : Rat) * L2.lo))) = q11EdgeS000G013082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2346037133341 : Int) * 1099511627776 = (2346037133341 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G013082F00LogY * q11EdgeS000G013082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G013082F00LogY * q11EdgeS000G013082F00LogP6) / ((1 : Rat) - (q11EdgeS000G013082F00LogY ^ 2))))) + ((q11EdgeS000G013082F00LogUp - q11EdgeS000G013082F00LogDown) / q11EdgeS000G013082F00LogDown)) + ((q11EdgeS000G013082F00LogK : Rat) * L2.hi))) = q11EdgeS000G013082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G013082F00LogValue : QI := ⟨((586509283335 : Rat) / 274877906944), ((2346037133341 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G013082F00LogValue_exact : logI q11EdgeS000G013082F00LogArgument = q11EdgeS000G013082F00LogValue := by
  refine q11LogI082_exact q11EdgeS000G013082F00LogArgument q11EdgeS000G013082F00LogK q11EdgeS000G013082F00LogPositive q11EdgeS000G013082F00LogValue q11EdgeS000G013082F00LogK_exact q11EdgeS000G013082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G013082F00LogArgument = N3.frac (1319990820432117252823631429652152265561) (156283508246437647231616054164025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (156283508246437647231616054164025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 156283508246437647231616054164024999999 rfl
  have hInt7 : (0 : Int) * 156283508246437647231616054164025000000 < (1319990820432117252823631429652152265561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1319990820432117252823631429652152265560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G013082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G013082F00LogPositive.lo = N3.frac (586509283335) (274877906944) := rfl
  have hBridge10 : q11EdgeS000G013082F00LogPositive.hi = N3.frac (2346037133341) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G013082F00LogValue.lo = N3.frac (586509283335) (274877906944) := rfl
  have hBridge12 : q11EdgeS000G013082F00LogValue.hi = N3.frac (2346037133341) (1099511627776) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (586509283335 : Int) * 274877906944 = (586509283335 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS000G013082F00LogPositive.lo = q11EdgeS000G013082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2346037133341 : Int) * 1099511627776 = (2346037133341 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G013082F00LogPositive.hi = q11EdgeS000G013082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G013082F00AtanMagnitude : Rat := ((12110156274083481527 : Rat) / 98801477500000000)
def q11EdgeS000G013082F00AtanReduced : Rat := ((98801477500000000 : Rat) / 12110156274083481527)
def q11EdgeS000G013082F00AtanRatio : Rat := ((98801477500000000 : Rat) / 12110156274083481527)
def q11EdgeS000G013082F00AtanDown : Rat := ((8970435301 : Rat) / 1099511627776)
def q11EdgeS000G013082F00AtanUp : Rat := ((4485217651 : Rat) / 549755813888)
def q11EdgeS000G013082F00AtanIndex : Nat := 0
theorem q11EdgeS000G013082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G013082F00AtanArgument = q11EdgeS000G013082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS000G013082F00AtanArgument = N3.frac (12110156274083481527) (98801477500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (98801477500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98801477499999999 rfl
  have hInt5 : (0 : Int) * 98801477500000000 ≤ (12110156274083481527 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12110156274083481527 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G013082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G013082F00AtanMagnitude = N3.frac (12110156274083481527) (98801477500000000) := rfl
  have hInt8 : (98801477500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (98801477500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12110156274083481527 : Int) * 98801477500000000 = (12110156274083481527 : Int) * 98801477500000000 := rfl
  have hBridge11 : q11EdgeS000G013082F00AtanArgument = q11EdgeS000G013082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G013082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS000G013082F00AtanMagnitude = q11EdgeS000G013082F00AtanReduced := by
  have hBridge1 : q11EdgeS000G013082F00AtanMagnitude = N3.frac (12110156274083481527) (98801477500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (98801477500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98801477499999999 rfl
  have hInt5 : (1 : Int) * 98801477500000000 < (12110156274083481527 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12011354796583481526 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G013082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (98801477500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12110156274083481527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12110156274083481527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 98801477500000000 * (12110156274083481527 : Int) = (98801477500000000 : Int) * 1 * (12110156274083481527 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G013082F00AtanMagnitude) = N3.frac (98801477500000000) (12110156274083481527) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G013082F00AtanReduced = N3.frac (98801477500000000) (12110156274083481527) := rfl
  have hInt14 : (12110156274083481527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (12110156274083481527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (98801477500000000 : Int) * 12110156274083481527 = (98801477500000000 : Int) * 12110156274083481527 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G013082F00AtanMagnitude) = q11EdgeS000G013082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G013082F00AtanIndex_exact : atIdx q11EdgeS000G013082F00AtanReduced = q11EdgeS000G013082F00AtanIndex := by
  have hBridge1 : q11EdgeS000G013082F00AtanReduced = N3.frac (98801477500000000) (12110156274083481527) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (12110156274083481527 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12110156274083481526 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (98801477500000000 : Int) * 8 < (1 : Int) * 12110156274083481527 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11319744454083481526 rfl
  have hBridge13 : q11EdgeS000G013082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G013082F00AtanIndex]
theorem q11EdgeS000G013082F00AtanRatio_exact : (q11EdgeS000G013082F00AtanReduced - (q11EdgeS000G013082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS000G013082F00AtanReduced * ((q11EdgeS000G013082F00AtanIndex : Rat) / 4)) = q11EdgeS000G013082F00AtanRatio := by
  have hBridge1 : q11EdgeS000G013082F00AtanReduced = N3.frac (98801477500000000) (12110156274083481527) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G013082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G013082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G013082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G013082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (12110156274083481527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12110156274083481527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((98801477500000000 : Int) * 1 - (0 : Int) * 12110156274083481527) * (12110156274083481527 : Int) = (98801477500000000 : Int) * 12110156274083481527 * 1 := rfl
  have hBridge16 : (q11EdgeS000G013082F00AtanReduced - ((q11EdgeS000G013082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (98801477500000000) (12110156274083481527) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (12110156274083481527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (98801477500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 12110156274083481527 * 1 := rfl
  have hBridge22 : (q11EdgeS000G013082F00AtanReduced * ((q11EdgeS000G013082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G013082F00AtanReduced * ((q11EdgeS000G013082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (12110156274083481527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12110156274083481527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (98801477500000000 : Int) * 1 * (12110156274083481527 : Int) = (98801477500000000 : Int) * 12110156274083481527 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G013082F00AtanReduced - ((q11EdgeS000G013082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G013082F00AtanReduced * ((q11EdgeS000G013082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (98801477500000000) (12110156274083481527) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G013082F00AtanRatio = N3.frac (98801477500000000) (12110156274083481527) := rfl
  have hInt35 : (12110156274083481527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (12110156274083481527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (98801477500000000 : Int) * 12110156274083481527 = (98801477500000000 : Int) * 12110156274083481527 := rfl
  have hBridge38 : ((q11EdgeS000G013082F00AtanReduced - ((q11EdgeS000G013082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G013082F00AtanReduced * ((q11EdgeS000G013082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G013082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G013082F00AtanDown_exact : rdn q11EdgeS000G013082F00AtanRatio = q11EdgeS000G013082F00AtanDown := by
  have hBridge1 : q11EdgeS000G013082F00AtanRatio = N3.frac (98801477500000000) (12110156274083481527) := rfl
  have hInt2 : 0 < (12110156274083481527 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (8970435301 : Int) * 12110156274083481527 ≤ (98801477500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11033744929217815373 rfl
  have hInt4 : (98801477500000000 : Int) * 1099511627776 < ((8970435301 : Int)+1) * 12110156274083481527 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1076411344865666153 rfl
  have hBridge5 : (rdn q11EdgeS000G013082F00AtanRatio) = N3.frac (8970435301) 1099511627776 := root129_rdn_cert (8970435301 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G013082F00AtanDown = N3.frac (8970435301) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8970435301 : Int) * 1099511627776 = (8970435301 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G013082F00AtanRatio) = q11EdgeS000G013082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G013082F00AtanUp_exact : rup q11EdgeS000G013082F00AtanRatio = q11EdgeS000G013082F00AtanUp := by
  have hBridge1 : q11EdgeS000G013082F00AtanRatio = N3.frac (98801477500000000) (12110156274083481527) := rfl
  have hInt2 : 0 < (12110156274083481527 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((8970435302 : Int)-1) * 12110156274083481527 < (98801477500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11033744929217815372 rfl
  have hInt4 : (98801477500000000 : Int) * 1099511627776 ≤ (8970435302 : Int) * 12110156274083481527 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1076411344865666154 rfl
  have hBridge5 : (rup q11EdgeS000G013082F00AtanRatio) = N3.frac (8970435302) 1099511627776 := root129_rup_cert (8970435302 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G013082F00AtanUp = N3.frac (4485217651) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8970435302 : Int) * 549755813888 = (4485217651 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G013082F00AtanRatio) = q11EdgeS000G013082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G013082F00AtanH0 : Rat := ((8947297313960266324104347359199888135793847900430296555899111556060910967545097211233404803819661291453367830129364967068253 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G013082F00AtanH1 : Rat := ((2466966503271962966520290938741806373953735858571936409133472284186855627005057258170576412427527387 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G013082F00AtanH2 : Rat := ((1224366804355473408212294359867220323831915744716007147887758998405947682093 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G013082F00AtanH3 : Rat := ((144681171889753712489268723900649654243792557843535 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G013082F00AtanH4 : Rat := ((13297459797375516079122527 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G013082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G013082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G013082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G013082F00AtanP1 : Rat := ((80468709489426960601 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G013082F00AtanP2 : Rat := ((6475213206893792578251417981132806281201 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G013082F00AtanP3 : Rat := ((521052050427637307979156164148466236719604380646927153961801 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G013082F00AtanP4 : Rat := ((41928386074731793449035605372251329278832633054947365587540984858688439086002401 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G013082F00AtanP5 : Rat := ((3373923118408127499559826973361748022572598282623437413237264101709370939381797408449394564818403001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G013082F00AtanP6 : Rat := ((271495239254845092140915020375049334293617168542453860117243518724261586066514443058777791984279447109875775290167163601 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G013082F00AtanH6_exact : hsum (-q11EdgeS000G013082F00AtanDown ^ 2) 6 0 = q11EdgeS000G013082F00AtanH6 := by
  have hBridge1 : q11EdgeS000G013082F00AtanDown = N3.frac (8970435301) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8970435301 : Int) * (8970435301 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (80468709489426960601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G013082F00AtanDown * q11EdgeS000G013082F00AtanDown) = N3.frac (80468709489426960601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082F00AtanDown ^ 2) = (q11EdgeS000G013082F00AtanDown * q11EdgeS000G013082F00AtanDown) := pow_two q11EdgeS000G013082F00AtanDown
  have hBridge8 : (q11EdgeS000G013082F00AtanDown ^ 2) = N3.frac (80468709489426960601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G013082F00AtanDown ^ 2)) = N3.frac (-80468709489426960601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (80468709489426960601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G013082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G013082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G013082F00AtanH5_exact : hsum (-q11EdgeS000G013082F00AtanDown ^ 2) 5 1 = q11EdgeS000G013082F00AtanH5 := by
  have hBridge1 : q11EdgeS000G013082F00AtanDown = N3.frac (8970435301) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8970435301 : Int) * (8970435301 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (80468709489426960601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G013082F00AtanDown * q11EdgeS000G013082F00AtanDown) = N3.frac (80468709489426960601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082F00AtanDown ^ 2) = (q11EdgeS000G013082F00AtanDown * q11EdgeS000G013082F00AtanDown) := pow_two q11EdgeS000G013082F00AtanDown
  have hBridge8 : (q11EdgeS000G013082F00AtanDown ^ 2) = N3.frac (80468709489426960601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G013082F00AtanDown ^ 2)) = N3.frac (-80468709489426960601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (80468709489426960601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G013082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G013082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-80468709489426960601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G013082F00AtanDown ^ 2)) * q11EdgeS000G013082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G013082F00AtanDown ^ 2)) * q11EdgeS000G013082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G013082F00AtanDown ^ 2)) * q11EdgeS000G013082F00AtanH6)) = q11EdgeS000G013082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G013082F00AtanDown ^ 2) 5 0 q11EdgeS000G013082F00AtanH6 q11EdgeS000G013082F00AtanH5 q11EdgeS000G013082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_997f28f15175ad02 : q11EdgeS000G013082F00AtanH4 = N3.frac (13297459797375516079122527) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G013082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082F00AtanH4_exact : hsum (-q11EdgeS000G013082F00AtanDown ^ 2) 4 2 = q11EdgeS000G013082F00AtanH4 := by
  have hBridge1 : q11EdgeS000G013082F00AtanDown = N3.frac (8970435301) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8970435301 : Int) * (8970435301 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (80468709489426960601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G013082F00AtanDown * q11EdgeS000G013082F00AtanDown) = N3.frac (80468709489426960601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082F00AtanDown ^ 2) = (q11EdgeS000G013082F00AtanDown * q11EdgeS000G013082F00AtanDown) := pow_two q11EdgeS000G013082F00AtanDown
  have hBridge8 : (q11EdgeS000G013082F00AtanDown ^ 2) = N3.frac (80468709489426960601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G013082F00AtanDown ^ 2)) = N3.frac (-80468709489426960601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (80468709489426960601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G013082F00AtanH4 = N3.frac (13297459797375516079122527) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_997f28f15175ad02
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G013082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-80468709489426960601 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-80468709489426960601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G013082F00AtanDown ^ 2)) * q11EdgeS000G013082F00AtanH5) = N3.frac (-80468709489426960601) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-80468709489426960601 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13297459797375516079122527 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G013082F00AtanDown ^ 2)) * q11EdgeS000G013082F00AtanH5)) = N3.frac (13297459797375516079122527) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13297459797375516079122527 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13297459797375516079122527 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G013082F00AtanDown ^ 2)) * q11EdgeS000G013082F00AtanH5)) = q11EdgeS000G013082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G013082F00AtanDown ^ 2) 4 1 q11EdgeS000G013082F00AtanH5 q11EdgeS000G013082F00AtanH4 q11EdgeS000G013082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d8627afc5537de1e : q11EdgeS000G013082F00AtanH3 = N3.frac (144681171889753712489268723900649654243792557843535) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G013082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082F00AtanH3_exact : hsum (-q11EdgeS000G013082F00AtanDown ^ 2) 3 3 = q11EdgeS000G013082F00AtanH3 := by
  have hBridge1 : q11EdgeS000G013082F00AtanDown = N3.frac (8970435301) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8970435301 : Int) * (8970435301 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (80468709489426960601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G013082F00AtanDown * q11EdgeS000G013082F00AtanDown) = N3.frac (80468709489426960601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082F00AtanDown ^ 2) = (q11EdgeS000G013082F00AtanDown * q11EdgeS000G013082F00AtanDown) := pow_two q11EdgeS000G013082F00AtanDown
  have hBridge8 : (q11EdgeS000G013082F00AtanDown ^ 2) = N3.frac (80468709489426960601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G013082F00AtanDown ^ 2)) = N3.frac (-80468709489426960601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (80468709489426960601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G013082F00AtanH3 = N3.frac (144681171889753712489268723900649654243792557843535) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d8627afc5537de1e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G013082F00AtanH4 = N3.frac (13297459797375516079122527) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_997f28f15175ad02
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-80468709489426960601 : Int) * (13297459797375516079122527 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-1070029429382344699439219751766386020680558727 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G013082F00AtanDown ^ 2)) * q11EdgeS000G013082F00AtanH4) = N3.frac (-1070029429382344699439219751766386020680558727) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-1070029429382344699439219751766386020680558727 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144681171889753712489268723900649654243792557843535 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G013082F00AtanDown ^ 2)) * q11EdgeS000G013082F00AtanH4)) = N3.frac (144681171889753712489268723900649654243792557843535) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144681171889753712489268723900649654243792557843535 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144681171889753712489268723900649654243792557843535 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G013082F00AtanDown ^ 2)) * q11EdgeS000G013082F00AtanH4)) = q11EdgeS000G013082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G013082F00AtanDown ^ 2) 3 2 q11EdgeS000G013082F00AtanH4 q11EdgeS000G013082F00AtanH3 q11EdgeS000G013082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_425cd1b7c12350ab : q11EdgeS000G013082F00AtanH2 = N3.frac (1224366804355473408212294359867220323831915744716007147887758998405947682093) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G013082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082F00AtanH2_exact : hsum (-q11EdgeS000G013082F00AtanDown ^ 2) 2 4 = q11EdgeS000G013082F00AtanH2 := by
  have hBridge1 : q11EdgeS000G013082F00AtanDown = N3.frac (8970435301) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8970435301 : Int) * (8970435301 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (80468709489426960601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G013082F00AtanDown * q11EdgeS000G013082F00AtanDown) = N3.frac (80468709489426960601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082F00AtanDown ^ 2) = (q11EdgeS000G013082F00AtanDown * q11EdgeS000G013082F00AtanDown) := pow_two q11EdgeS000G013082F00AtanDown
  have hBridge8 : (q11EdgeS000G013082F00AtanDown ^ 2) = N3.frac (80468709489426960601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G013082F00AtanDown ^ 2)) = N3.frac (-80468709489426960601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (80468709489426960601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G013082F00AtanH2 = N3.frac (1224366804355473408212294359867220323831915744716007147887758998405947682093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_425cd1b7c12350ab
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G013082F00AtanH3 = N3.frac (144681171889753712489268723900649654243792557843535) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d8627afc5537de1e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-80468709489426960601 : Int) * (144681171889753712489268723900649654243792557843535 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-11642307189386437786161629524441527306119163759358018102819817967564535 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G013082F00AtanDown ^ 2)) * q11EdgeS000G013082F00AtanH3) = N3.frac (-11642307189386437786161629524441527306119163759358018102819817967564535) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-11642307189386437786161629524441527306119163759358018102819817967564535 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224366804355473408212294359867220323831915744716007147887758998405947682093 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G013082F00AtanDown ^ 2)) * q11EdgeS000G013082F00AtanH3)) = N3.frac (1224366804355473408212294359867220323831915744716007147887758998405947682093) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224366804355473408212294359867220323831915744716007147887758998405947682093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224366804355473408212294359867220323831915744716007147887758998405947682093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G013082F00AtanDown ^ 2)) * q11EdgeS000G013082F00AtanH3)) = q11EdgeS000G013082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G013082F00AtanDown ^ 2) 2 3 q11EdgeS000G013082F00AtanH3 q11EdgeS000G013082F00AtanH2 q11EdgeS000G013082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b9647f1c70981f4f : q11EdgeS000G013082F00AtanH1 = N3.frac (2466966503271962966520290938741806373953735858571936409133472284186855627005057258170576412427527387) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G013082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082F00AtanH1_exact : hsum (-q11EdgeS000G013082F00AtanDown ^ 2) 1 5 = q11EdgeS000G013082F00AtanH1 := by
  have hBridge1 : q11EdgeS000G013082F00AtanDown = N3.frac (8970435301) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8970435301 : Int) * (8970435301 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (80468709489426960601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G013082F00AtanDown * q11EdgeS000G013082F00AtanDown) = N3.frac (80468709489426960601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082F00AtanDown ^ 2) = (q11EdgeS000G013082F00AtanDown * q11EdgeS000G013082F00AtanDown) := pow_two q11EdgeS000G013082F00AtanDown
  have hBridge8 : (q11EdgeS000G013082F00AtanDown ^ 2) = N3.frac (80468709489426960601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G013082F00AtanDown ^ 2)) = N3.frac (-80468709489426960601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (80468709489426960601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G013082F00AtanH1 = N3.frac (2466966503271962966520290938741806373953735858571936409133472284186855627005057258170576412427527387) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b9647f1c70981f4f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G013082F00AtanH2 = N3.frac (1224366804355473408212294359867220323831915744716007147887758998405947682093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_425cd1b7c12350ab
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-80468709489426960601 : Int) * (1224366804355473408212294359867220323831915744716007147887758998405947682093 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-98523216688178645959131884026318412387864749997540155360772847808156271582577105944797984217893 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G013082F00AtanDown ^ 2)) * q11EdgeS000G013082F00AtanH2) = N3.frac (-98523216688178645959131884026318412387864749997540155360772847808156271582577105944797984217893) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-98523216688178645959131884026318412387864749997540155360772847808156271582577105944797984217893 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466966503271962966520290938741806373953735858571936409133472284186855627005057258170576412427527387 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G013082F00AtanDown ^ 2)) * q11EdgeS000G013082F00AtanH2)) = N3.frac (2466966503271962966520290938741806373953735858571936409133472284186855627005057258170576412427527387) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466966503271962966520290938741806373953735858571936409133472284186855627005057258170576412427527387 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466966503271962966520290938741806373953735858571936409133472284186855627005057258170576412427527387 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G013082F00AtanDown ^ 2)) * q11EdgeS000G013082F00AtanH2)) = q11EdgeS000G013082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G013082F00AtanDown ^ 2) 1 4 q11EdgeS000G013082F00AtanH2 q11EdgeS000G013082F00AtanH1 q11EdgeS000G013082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_33a4e9d73dc884c4 : q11EdgeS000G013082F00AtanH0 = N3.frac (8947297313960266324104347359199888135793847900430296555899111556060910967545097211233404803819661291453367830129364967068253) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G013082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082F00AtanH0_exact : hsum (-q11EdgeS000G013082F00AtanDown ^ 2) 0 6 = q11EdgeS000G013082F00AtanH0 := by
  have hBridge1 : q11EdgeS000G013082F00AtanDown = N3.frac (8970435301) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8970435301 : Int) * (8970435301 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (80468709489426960601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G013082F00AtanDown * q11EdgeS000G013082F00AtanDown) = N3.frac (80468709489426960601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082F00AtanDown ^ 2) = (q11EdgeS000G013082F00AtanDown * q11EdgeS000G013082F00AtanDown) := pow_two q11EdgeS000G013082F00AtanDown
  have hBridge8 : (q11EdgeS000G013082F00AtanDown ^ 2) = N3.frac (80468709489426960601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G013082F00AtanDown ^ 2)) = N3.frac (-80468709489426960601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (80468709489426960601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G013082F00AtanH0 = N3.frac (8947297313960266324104347359199888135793847900430296555899111556060910967545097211233404803819661291453367830129364967068253) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_33a4e9d73dc884c4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G013082F00AtanH1 = N3.frac (2466966503271962966520290938741806373953735858571936409133472284186855627005057258170576412427527387) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b9647f1c70981f4f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-80468709489426960601 : Int) * (2466966503271962966520290938741806373953735858571936409133472284186855627005057258170576412427527387 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-198513610871939053412571790548008758582671722962916059123114352433042743257528158316345296016294472036660756205097479587 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G013082F00AtanDown ^ 2)) * q11EdgeS000G013082F00AtanH1) = N3.frac (-198513610871939053412571790548008758582671722962916059123114352433042743257528158316345296016294472036660756205097479587) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-198513610871939053412571790548008758582671722962916059123114352433042743257528158316345296016294472036660756205097479587 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8947297313960266324104347359199888135793847900430296555899111556060910967545097211233404803819661291453367830129364967068253 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G013082F00AtanDown ^ 2)) * q11EdgeS000G013082F00AtanH1)) = N3.frac (8947297313960266324104347359199888135793847900430296555899111556060910967545097211233404803819661291453367830129364967068253) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8947297313960266324104347359199888135793847900430296555899111556060910967545097211233404803819661291453367830129364967068253 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8947297313960266324104347359199888135793847900430296555899111556060910967545097211233404803819661291453367830129364967068253 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G013082F00AtanDown ^ 2)) * q11EdgeS000G013082F00AtanH1)) = q11EdgeS000G013082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G013082F00AtanDown ^ 2) 0 5 q11EdgeS000G013082F00AtanH1 q11EdgeS000G013082F00AtanH0 q11EdgeS000G013082F00AtanH1_exact hBridge33
theorem q11EdgeS000G013082F00AtanP0_exact : (q11EdgeS000G013082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G013082F00AtanP0 := by
  have hBridge1 : q11EdgeS000G013082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G013082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_63d89a7df3cec987 : q11EdgeS000G013082F00AtanP1 = N3.frac (80468709489426960601) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G013082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082F00AtanP1_exact : (q11EdgeS000G013082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G013082F00AtanP1 := by
  have hBridge1 : q11EdgeS000G013082F00AtanP1 = N3.frac (80468709489426960601) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_63d89a7df3cec987
  have hBridge2 : q11EdgeS000G013082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G013082F00AtanDown = N3.frac (8970435301) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8970435301 : Int) * (8970435301 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (80468709489426960601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G013082F00AtanDown * q11EdgeS000G013082F00AtanDown) = N3.frac (80468709489426960601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082F00AtanDown ^ 2) = (q11EdgeS000G013082F00AtanDown * q11EdgeS000G013082F00AtanDown) := pow_two q11EdgeS000G013082F00AtanDown
  have hBridge10 : (q11EdgeS000G013082F00AtanDown ^ 2) = N3.frac (80468709489426960601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (80468709489426960601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (80468709489426960601 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G013082F00AtanP0 * (q11EdgeS000G013082F00AtanDown ^ 2)) = N3.frac (80468709489426960601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (80468709489426960601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (80468709489426960601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G013082F00AtanP0 * (q11EdgeS000G013082F00AtanDown ^ 2)) = q11EdgeS000G013082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082F00AtanDown ^ 2) 0 q11EdgeS000G013082F00AtanP0 q11EdgeS000G013082F00AtanP1 q11EdgeS000G013082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_2f3b911bb9b072ba : q11EdgeS000G013082F00AtanP2 = N3.frac (6475213206893792578251417981132806281201) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G013082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082F00AtanP2_exact : (q11EdgeS000G013082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G013082F00AtanP2 := by
  have hBridge1 : q11EdgeS000G013082F00AtanP2 = N3.frac (6475213206893792578251417981132806281201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2f3b911bb9b072ba
  have hBridge2 : q11EdgeS000G013082F00AtanP1 = N3.frac (80468709489426960601) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_63d89a7df3cec987
  have hBridge3 : q11EdgeS000G013082F00AtanDown = N3.frac (8970435301) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8970435301 : Int) * (8970435301 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (80468709489426960601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G013082F00AtanDown * q11EdgeS000G013082F00AtanDown) = N3.frac (80468709489426960601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082F00AtanDown ^ 2) = (q11EdgeS000G013082F00AtanDown * q11EdgeS000G013082F00AtanDown) := pow_two q11EdgeS000G013082F00AtanDown
  have hBridge10 : (q11EdgeS000G013082F00AtanDown ^ 2) = N3.frac (80468709489426960601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (80468709489426960601 : Int) * (80468709489426960601 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (6475213206893792578251417981132806281201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G013082F00AtanP1 * (q11EdgeS000G013082F00AtanDown ^ 2)) = N3.frac (6475213206893792578251417981132806281201) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6475213206893792578251417981132806281201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (6475213206893792578251417981132806281201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G013082F00AtanP1 * (q11EdgeS000G013082F00AtanDown ^ 2)) = q11EdgeS000G013082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082F00AtanDown ^ 2) 1 q11EdgeS000G013082F00AtanP1 q11EdgeS000G013082F00AtanP2 q11EdgeS000G013082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_6636626e9199aca7 : q11EdgeS000G013082F00AtanP3 = N3.frac (521052050427637307979156164148466236719604380646927153961801) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G013082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082F00AtanP3_exact : (q11EdgeS000G013082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G013082F00AtanP3 := by
  have hBridge1 : q11EdgeS000G013082F00AtanP3 = N3.frac (521052050427637307979156164148466236719604380646927153961801) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6636626e9199aca7
  have hBridge2 : q11EdgeS000G013082F00AtanP2 = N3.frac (6475213206893792578251417981132806281201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2f3b911bb9b072ba
  have hBridge3 : q11EdgeS000G013082F00AtanDown = N3.frac (8970435301) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8970435301 : Int) * (8970435301 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (80468709489426960601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G013082F00AtanDown * q11EdgeS000G013082F00AtanDown) = N3.frac (80468709489426960601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082F00AtanDown ^ 2) = (q11EdgeS000G013082F00AtanDown * q11EdgeS000G013082F00AtanDown) := pow_two q11EdgeS000G013082F00AtanDown
  have hBridge10 : (q11EdgeS000G013082F00AtanDown ^ 2) = N3.frac (80468709489426960601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6475213206893792578251417981132806281201 : Int) * (80468709489426960601 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (521052050427637307979156164148466236719604380646927153961801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G013082F00AtanP2 * (q11EdgeS000G013082F00AtanDown ^ 2)) = N3.frac (521052050427637307979156164148466236719604380646927153961801) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (521052050427637307979156164148466236719604380646927153961801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (521052050427637307979156164148466236719604380646927153961801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G013082F00AtanP2 * (q11EdgeS000G013082F00AtanDown ^ 2)) = q11EdgeS000G013082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082F00AtanDown ^ 2) 2 q11EdgeS000G013082F00AtanP2 q11EdgeS000G013082F00AtanP3 q11EdgeS000G013082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f6dcdf8b1b1770e8 : q11EdgeS000G013082F00AtanP4 = N3.frac (41928386074731793449035605372251329278832633054947365587540984858688439086002401) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G013082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082F00AtanP4_exact : (q11EdgeS000G013082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G013082F00AtanP4 := by
  have hBridge1 : q11EdgeS000G013082F00AtanP4 = N3.frac (41928386074731793449035605372251329278832633054947365587540984858688439086002401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f6dcdf8b1b1770e8
  have hBridge2 : q11EdgeS000G013082F00AtanP3 = N3.frac (521052050427637307979156164148466236719604380646927153961801) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6636626e9199aca7
  have hBridge3 : q11EdgeS000G013082F00AtanDown = N3.frac (8970435301) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8970435301 : Int) * (8970435301 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (80468709489426960601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G013082F00AtanDown * q11EdgeS000G013082F00AtanDown) = N3.frac (80468709489426960601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082F00AtanDown ^ 2) = (q11EdgeS000G013082F00AtanDown * q11EdgeS000G013082F00AtanDown) := pow_two q11EdgeS000G013082F00AtanDown
  have hBridge10 : (q11EdgeS000G013082F00AtanDown ^ 2) = N3.frac (80468709489426960601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (521052050427637307979156164148466236719604380646927153961801 : Int) * (80468709489426960601 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (41928386074731793449035605372251329278832633054947365587540984858688439086002401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G013082F00AtanP3 * (q11EdgeS000G013082F00AtanDown ^ 2)) = N3.frac (41928386074731793449035605372251329278832633054947365587540984858688439086002401) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (41928386074731793449035605372251329278832633054947365587540984858688439086002401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (41928386074731793449035605372251329278832633054947365587540984858688439086002401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G013082F00AtanP3 * (q11EdgeS000G013082F00AtanDown ^ 2)) = q11EdgeS000G013082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082F00AtanDown ^ 2) 3 q11EdgeS000G013082F00AtanP3 q11EdgeS000G013082F00AtanP4 q11EdgeS000G013082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_79b8e9bb0479f61e : q11EdgeS000G013082F00AtanP5 = N3.frac (3373923118408127499559826973361748022572598282623437413237264101709370939381797408449394564818403001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G013082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082F00AtanP5_exact : (q11EdgeS000G013082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G013082F00AtanP5 := by
  have hBridge1 : q11EdgeS000G013082F00AtanP5 = N3.frac (3373923118408127499559826973361748022572598282623437413237264101709370939381797408449394564818403001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_79b8e9bb0479f61e
  have hBridge2 : q11EdgeS000G013082F00AtanP4 = N3.frac (41928386074731793449035605372251329278832633054947365587540984858688439086002401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f6dcdf8b1b1770e8
  have hBridge3 : q11EdgeS000G013082F00AtanDown = N3.frac (8970435301) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8970435301 : Int) * (8970435301 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (80468709489426960601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G013082F00AtanDown * q11EdgeS000G013082F00AtanDown) = N3.frac (80468709489426960601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082F00AtanDown ^ 2) = (q11EdgeS000G013082F00AtanDown * q11EdgeS000G013082F00AtanDown) := pow_two q11EdgeS000G013082F00AtanDown
  have hBridge10 : (q11EdgeS000G013082F00AtanDown ^ 2) = N3.frac (80468709489426960601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (41928386074731793449035605372251329278832633054947365587540984858688439086002401 : Int) * (80468709489426960601 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (3373923118408127499559826973361748022572598282623437413237264101709370939381797408449394564818403001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G013082F00AtanP4 * (q11EdgeS000G013082F00AtanDown ^ 2)) = N3.frac (3373923118408127499559826973361748022572598282623437413237264101709370939381797408449394564818403001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3373923118408127499559826973361748022572598282623437413237264101709370939381797408449394564818403001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (3373923118408127499559826973361748022572598282623437413237264101709370939381797408449394564818403001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G013082F00AtanP4 * (q11EdgeS000G013082F00AtanDown ^ 2)) = q11EdgeS000G013082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082F00AtanDown ^ 2) 4 q11EdgeS000G013082F00AtanP4 q11EdgeS000G013082F00AtanP5 q11EdgeS000G013082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b6f422b5f40a8d2d : q11EdgeS000G013082F00AtanP6 = N3.frac (271495239254845092140915020375049334293617168542453860117243518724261586066514443058777791984279447109875775290167163601) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G013082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082F00AtanP6_exact : (q11EdgeS000G013082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G013082F00AtanP6 := by
  have hBridge1 : q11EdgeS000G013082F00AtanP6 = N3.frac (271495239254845092140915020375049334293617168542453860117243518724261586066514443058777791984279447109875775290167163601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b6f422b5f40a8d2d
  have hBridge2 : q11EdgeS000G013082F00AtanP5 = N3.frac (3373923118408127499559826973361748022572598282623437413237264101709370939381797408449394564818403001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_79b8e9bb0479f61e
  have hBridge3 : q11EdgeS000G013082F00AtanDown = N3.frac (8970435301) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8970435301 : Int) * (8970435301 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (80468709489426960601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G013082F00AtanDown * q11EdgeS000G013082F00AtanDown) = N3.frac (80468709489426960601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082F00AtanDown ^ 2) = (q11EdgeS000G013082F00AtanDown * q11EdgeS000G013082F00AtanDown) := pow_two q11EdgeS000G013082F00AtanDown
  have hBridge10 : (q11EdgeS000G013082F00AtanDown ^ 2) = N3.frac (80468709489426960601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3373923118408127499559826973361748022572598282623437413237264101709370939381797408449394564818403001 : Int) * (80468709489426960601 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (271495239254845092140915020375049334293617168542453860117243518724261586066514443058777791984279447109875775290167163601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G013082F00AtanP5 * (q11EdgeS000G013082F00AtanDown ^ 2)) = N3.frac (271495239254845092140915020375049334293617168542453860117243518724261586066514443058777791984279447109875775290167163601) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (271495239254845092140915020375049334293617168542453860117243518724261586066514443058777791984279447109875775290167163601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (271495239254845092140915020375049334293617168542453860117243518724261586066514443058777791984279447109875775290167163601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G013082F00AtanP5 * (q11EdgeS000G013082F00AtanDown ^ 2)) = q11EdgeS000G013082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082F00AtanDown ^ 2) 5 q11EdgeS000G013082F00AtanP5 q11EdgeS000G013082F00AtanP6 q11EdgeS000G013082F00AtanP5_exact hBridge19
def q11EdgeS000G013082F00AtanSeries : QI := ⟨((1261387121414312723299051667739427726257142531457525026392543632422720672497233114742910250173309241671877521277616754703739324113805167591217700656597806704099 : Rat) / (45045 * 2 ^ 520)), ((1261387121554931886748035554679544987850341922004280662658281537103783897116719114756946798632192804572897012821357190111266348006251738742168406391366712465949 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G013082F00AtanShifted : QI := ⟨((1261387121414312723299051667739427726257142531457525026392543632422720672497233114742910250173309241671877521277616754703739324113805167591217700656597806704099 : Rat) / (45045 * 2 ^ 520)), ((1261387121554931886748035554679544987850341922004280662658281537103783897116719114756946798632192804572897012821357190111266348006251738742168406391366712465949 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G013082F00AtanPositive : QI := ⟨((4608215545674648445161539458554197989194527196903430129260618417217767298766080056879048711843898353388825214045598809683451437955718778190494995912000936970444477690325686807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4608215545677330542867801015435941907577583812623860675638668118668467127963676034973370316194927789596990787911064517204506808377300422425660708375539812479958208555059062249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G013082F00AtanValue : QI := ⟨((1718138589899 : Rat) / 1099511627776), ((1718138589901 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_4b18b2b6fd48d823 : q11EdgeS000G013082F00AtanSeries.lo = N3.frac (1261387121414312723299051667739427726257142531457525026392543632422720672497233114742910250173309241671877521277616754703739324113805167591217700656597806704099) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G013082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c09946fc58c6e6db : q11EdgeS000G013082F00AtanSeries.hi = N3.frac (1261387121554931886748035554679544987850341922004280662658281537103783897116719114756946798632192804572897012821357190111266348006251738742168406391366712465949) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G013082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082F00AtanSeries_exact : atser q11EdgeS000G013082F00AtanRatio = q11EdgeS000G013082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G013082F00AtanRatio q11EdgeS000G013082F00AtanDown q11EdgeS000G013082F00AtanUp q11EdgeS000G013082F00AtanH0 q11EdgeS000G013082F00AtanP6 q11EdgeS000G013082F00AtanSeries
    q11EdgeS000G013082F00AtanDown_exact q11EdgeS000G013082F00AtanUp_exact q11EdgeS000G013082F00AtanH0_exact q11EdgeS000G013082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G013082F00AtanDown = N3.frac (8970435301) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G013082F00AtanUp = N3.frac (4485217651) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G013082F00AtanH0 = N3.frac (8947297313960266324104347359199888135793847900430296555899111556060910967545097211233404803819661291453367830129364967068253) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_33a4e9d73dc884c4
  have hBridge7 : q11EdgeS000G013082F00AtanP6 = N3.frac (271495239254845092140915020375049334293617168542453860117243518724261586066514443058777791984279447109875775290167163601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b6f422b5f40a8d2d
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (8970435301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8970435301 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G013082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (8970435301 : Int) * (8947297313960266324104347359199888135793847900430296555899111556060910967545097211233404803819661291453367830129364967068253 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (80261151673691653145107144758532803648576214864644665314936110097025836249484605333124788202606869286716540378730226897301759187599153 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G013082F00AtanDown * q11EdgeS000G013082F00AtanH0) = N3.frac (80261151673691653145107144758532803648576214864644665314936110097025836249484605333124788202606869286716540378730226897301759187599153) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (8970435301 : Int) * (271495239254845092140915020375049334293617168542453860117243518724261586066514443058777791984279447109875775290167163601 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (2435430478265103349827461765213476807964013347672894823959437259177570616809310894040814723130615189403192080387659042557452678901 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G013082F00AtanDown * q11EdgeS000G013082F00AtanP6) = N3.frac (2435430478265103349827461765213476807964013347672894823959437259177570616809310894040814723130615189403192080387659042557452678901) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2435430478265103349827461765213476807964013347672894823959437259177570616809310894040814723130615189403192080387659042557452678901 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (2435430478265103349827461765213476807964013347672894823959437259177570616809310894040814723130615189403192080387659042557452678901 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G013082F00AtanDown * q11EdgeS000G013082F00AtanP6) / (13 : Rat)) = N3.frac (2435430478265103349827461765213476807964013347672894823959437259177570616809310894040814723130615189403192080387659042557452678901) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((80261151673691653145107144758532803648576214864644665314936110097025836249484605333124788202606869286716540378730226897301759187599153 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (2435430478265103349827461765213476807964013347672894823959437259177570616809310894040814723130615189403192080387659042557452678901 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1261387121414312723299051667739427726257142531457525026392543632422720672497233114742910250173309241671877521277616754703739324113805167591217700656597806704099 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G013082F00AtanDown * q11EdgeS000G013082F00AtanH0) - ((q11EdgeS000G013082F00AtanDown * q11EdgeS000G013082F00AtanP6) / (13 : Rat))) = N3.frac (1261387121414312723299051667739427726257142531457525026392543632422720672497233114742910250173309241671877521277616754703739324113805167591217700656597806704099) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((80261151673691653145107144758532803648576214864644665314936110097025836249484605333124788202606869286716540378730226897301759187599153 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (2435430478265103349827461765213476807964013347672894823959437259177570616809310894040814723130615189403192080387659042557452678901 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1261387121414312723299051684616960940634308745761835059321937911613333171870394244781810456273873616160402016980462785998902586677926284677694865579744871488029 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G013082F00AtanDown * q11EdgeS000G013082F00AtanH0) + ((q11EdgeS000G013082F00AtanDown * q11EdgeS000G013082F00AtanP6) / (13 : Rat))) = N3.frac (1261387121414312723299051684616960940634308745761835059321937911613333171870394244781810456273873616160402016980462785998902586677926284677694865579744871488029) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((4485217651 : Int) * 1099511627776 - (8970435301 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G013082F00AtanUp - q11EdgeS000G013082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1261387121414312723299051684616960940634308745761835059321937911613333171870394244781810456273873616160402016980462785998902586677926284677694865579744871488029 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1261387121554931886748035554679544987850341922004280662658281537103783897116719114756946798632192804572897012821357190111266348006251738742168406391366712465949 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G013082F00AtanDown * q11EdgeS000G013082F00AtanH0) + ((q11EdgeS000G013082F00AtanDown * q11EdgeS000G013082F00AtanP6) / (13 : Rat))) + (q11EdgeS000G013082F00AtanUp - q11EdgeS000G013082F00AtanDown)) = N3.frac (1261387121554931886748035554679544987850341922004280662658281537103783897116719114756946798632192804572897012821357190111266348006251738742168406391366712465949) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G013082F00AtanSeries.lo = N3.frac (1261387121414312723299051667739427726257142531457525026392543632422720672497233114742910250173309241671877521277616754703739324113805167591217700656597806704099) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4b18b2b6fd48d823
  have hBridge52 : q11EdgeS000G013082F00AtanSeries.hi = N3.frac (1261387121554931886748035554679544987850341922004280662658281537103783897116719114756946798632192804572897012821357190111266348006251738742168406391366712465949) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c09946fc58c6e6db
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1261387121414312723299051667739427726257142531457525026392543632422720672497233114742910250173309241671877521277616754703739324113805167591217700656597806704099 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1261387121414312723299051667739427726257142531457525026392543632422720672497233114742910250173309241671877521277616754703739324113805167591217700656597806704099 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G013082F00AtanDown * q11EdgeS000G013082F00AtanH0) - ((q11EdgeS000G013082F00AtanDown * q11EdgeS000G013082F00AtanP6) / (13 : Rat))) = q11EdgeS000G013082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1261387121554931886748035554679544987850341922004280662658281537103783897116719114756946798632192804572897012821357190111266348006251738742168406391366712465949 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1261387121554931886748035554679544987850341922004280662658281537103783897116719114756946798632192804572897012821357190111266348006251738742168406391366712465949 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G013082F00AtanDown * q11EdgeS000G013082F00AtanH0) + ((q11EdgeS000G013082F00AtanDown * q11EdgeS000G013082F00AtanP6) / (13 : Rat))) + (q11EdgeS000G013082F00AtanUp - q11EdgeS000G013082F00AtanDown)) = q11EdgeS000G013082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_80ec3d046a7bd5a8 : q11EdgeS000G013082F00AtanShifted.lo = N3.frac (1261387121414312723299051667739427726257142531457525026392543632422720672497233114742910250173309241671877521277616754703739324113805167591217700656597806704099) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G013082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7c7450bb33b9f4b0 : q11EdgeS000G013082F00AtanShifted.hi = N3.frac (1261387121554931886748035554679544987850341922004280662658281537103783897116719114756946798632192804572897012821357190111266348006251738742168406391366712465949) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G013082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082F00AtanShifted_exact : atanS q11EdgeS000G013082F00AtanReduced = q11EdgeS000G013082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G013082F00AtanReduced q11EdgeS000G013082F00AtanRatio q11EdgeS000G013082F00AtanIndex q11EdgeS000G013082F00AtanSeries q11EdgeS000G013082F00AtanShifted
    q11EdgeS000G013082F00AtanIndex_exact q11EdgeS000G013082F00AtanRatio_exact q11EdgeS000G013082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G013082F00AtanSeries.lo = N3.frac (1261387121414312723299051667739427726257142531457525026392543632422720672497233114742910250173309241671877521277616754703739324113805167591217700656597806704099) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4b18b2b6fd48d823
  have hBridge5 : q11EdgeS000G013082F00AtanSeries.hi = N3.frac (1261387121554931886748035554679544987850341922004280662658281537103783897116719114756946798632192804572897012821357190111266348006251738742168406391366712465949) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c09946fc58c6e6db
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (1261387121414312723299051667739427726257142531457525026392543632422720672497233114742910250173309241671877521277616754703739324113805167591217700656597806704099 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1261387121414312723299051667739427726257142531457525026392543632422720672497233114742910250173309241671877521277616754703739324113805167591217700656597806704099 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G013082F00AtanSeries.lo) = N3.frac (1261387121414312723299051667739427726257142531457525026392543632422720672497233114742910250173309241671877521277616754703739324113805167591217700656597806704099) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (1261387121554931886748035554679544987850341922004280662658281537103783897116719114756946798632192804572897012821357190111266348006251738742168406391366712465949 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1261387121554931886748035554679544987850341922004280662658281537103783897116719114756946798632192804572897012821357190111266348006251738742168406391366712465949 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G013082F00AtanSeries.hi) = N3.frac (1261387121554931886748035554679544987850341922004280662658281537103783897116719114756946798632192804572897012821357190111266348006251738742168406391366712465949) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G013082F00AtanShifted.lo = N3.frac (1261387121414312723299051667739427726257142531457525026392543632422720672497233114742910250173309241671877521277616754703739324113805167591217700656597806704099) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_80ec3d046a7bd5a8
  have hBridge17 : q11EdgeS000G013082F00AtanShifted.hi = N3.frac (1261387121554931886748035554679544987850341922004280662658281537103783897116719114756946798632192804572897012821357190111266348006251738742168406391366712465949) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7c7450bb33b9f4b0
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (1261387121414312723299051667739427726257142531457525026392543632422720672497233114742910250173309241671877521277616754703739324113805167591217700656597806704099 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1261387121414312723299051667739427726257142531457525026392543632422720672497233114742910250173309241671877521277616754703739324113805167591217700656597806704099 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G013082F00AtanSeries.lo) = q11EdgeS000G013082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (1261387121554931886748035554679544987850341922004280662658281537103783897116719114756946798632192804572897012821357190111266348006251738742168406391366712465949 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1261387121554931886748035554679544987850341922004280662658281537103783897116719114756946798632192804572897012821357190111266348006251738742168406391366712465949 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G013082F00AtanSeries.hi) = q11EdgeS000G013082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G013082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_4c0e18cf657f615a : q11EdgeS000G013082F00AtanPositive.lo = N3.frac (4608215545674648445161539458554197989194527196903430129260618417217767298766080056879048711843898353388825214045598809683451437955718778190494995912000936970444477690325686807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G013082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0a74251bb1d49768 : q11EdgeS000G013082F00AtanPositive.hi = N3.frac (4608215545677330542867801015435941907577583812623860675638668118668467127963676034973370316194927789596990787911064517204506808377300422425660708375539812479958208555059062249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G013082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082F00AtanPositive_exact : atanP q11EdgeS000G013082F00AtanMagnitude = q11EdgeS000G013082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G013082F00AtanMagnitude q11EdgeS000G013082F00AtanReduced q11EdgeS000G013082F00AtanShifted q11EdgeS000G013082F00AtanPositive
    q11EdgeS000G013082F00AtanReduced_exact q11EdgeS000G013082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G013082F00AtanMagnitude = N3.frac (12110156274083481527) (98801477500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (98801477500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98801477499999999 rfl
  have hInt7 : (1 : Int) * 98801477500000000 < (12110156274083481527 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12011354796583481526 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G013082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G013082F00AtanShifted.lo = N3.frac (1261387121414312723299051667739427726257142531457525026392543632422720672497233114742910250173309241671877521277616754703739324113805167591217700656597806704099) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_80ec3d046a7bd5a8
  have hBridge24 : q11EdgeS000G013082F00AtanShifted.hi = N3.frac (1261387121554931886748035554679544987850341922004280662658281537103783897116719114756946798632192804572897012821357190111266348006251738742168406391366712465949) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7c7450bb33b9f4b0
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (1261387121554931886748035554679544987850341922004280662658281537103783897116719114756946798632192804572897012821357190111266348006251738742168406391366712465949 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4608215545674648445161539458554197989194527196903430129260618417217767298766080056879048711843898353388825214045598809683451437955718778190494995912000936970444477690325686807 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G013082F00AtanShifted.hi) = N3.frac (4608215545674648445161539458554197989194527196903430129260618417217767298766080056879048711843898353388825214045598809683451437955718778190494995912000936970444477690325686807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (1261387121414312723299051667739427726257142531457525026392543632422720672497233114742910250173309241671877521277616754703739324113805167591217700656597806704099 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4608215545677330542867801015435941907577583812623860675638668118668467127963676034973370316194927789596990787911064517204506808377300422425660708375539812479958208555059062249 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G013082F00AtanShifted.lo) = N3.frac (4608215545677330542867801015435941907577583812623860675638668118668467127963676034973370316194927789596990787911064517204506808377300422425660708375539812479958208555059062249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G013082F00AtanPositive.lo = N3.frac (4608215545674648445161539458554197989194527196903430129260618417217767298766080056879048711843898353388825214045598809683451437955718778190494995912000936970444477690325686807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4c0e18cf657f615a
  have hBridge46 : q11EdgeS000G013082F00AtanPositive.hi = N3.frac (4608215545677330542867801015435941907577583812623860675638668118668467127963676034973370316194927789596990787911064517204506808377300422425660708375539812479958208555059062249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0a74251bb1d49768
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4608215545674648445161539458554197989194527196903430129260618417217767298766080056879048711843898353388825214045598809683451437955718778190494995912000936970444477690325686807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4608215545674648445161539458554197989194527196903430129260618417217767298766080056879048711843898353388825214045598809683451437955718778190494995912000936970444477690325686807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G013082F00AtanShifted.hi) = q11EdgeS000G013082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4608215545677330542867801015435941907577583812623860675638668118668467127963676034973370316194927789596990787911064517204506808377300422425660708375539812479958208555059062249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4608215545677330542867801015435941907577583812623860675638668118668467127963676034973370316194927789596990787911064517204506808377300422425660708375539812479958208555059062249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G013082F00AtanShifted.lo) = q11EdgeS000G013082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G013082F00AtanValue_exact : atanI q11EdgeS000G013082F00AtanArgument = q11EdgeS000G013082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G013082F00AtanArgument q11EdgeS000G013082F00AtanMagnitude q11EdgeS000G013082F00AtanPositive q11EdgeS000G013082F00AtanValue
    q11EdgeS000G013082F00AtanMagnitude_exact q11EdgeS000G013082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G013082F00AtanArgument = N3.frac (12110156274083481527) (98801477500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (98801477500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98801477499999999 rfl
  have hInt7 : (0 : Int) * 98801477500000000 ≤ (12110156274083481527 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12110156274083481527 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G013082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G013082F00AtanPositive.lo = N3.frac (4608215545674648445161539458554197989194527196903430129260618417217767298766080056879048711843898353388825214045598809683451437955718778190494995912000936970444477690325686807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4c0e18cf657f615a
  have hBridge10 : q11EdgeS000G013082F00AtanPositive.hi = N3.frac (4608215545677330542867801015435941907577583812623860675638668118668467127963676034973370316194927789596990787911064517204506808377300422425660708375539812479958208555059062249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0a74251bb1d49768
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1718138589899 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4608215545674648445161539458554197989194527196903430129260618417217767298766080056879048711843898353388825214045598809683451437955718778190494995912000936970444477690325686807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1108564361060269701855339762876756441019576060189071281265293339641084878451838187693680543585704693252252924323685980109716295374522393815537003128882345920112748749737951232 rfl
  have hInt13 : (4608215545674648445161539458554197989194527196903430129260618417217767298766080056879048711843898353388825214045598809683451437955718778190494995912000936970444477690325686807 : Int) * 1099511627776 < ((1718138589899 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1840433237593364508839542834995227635212396759091125787580203853876722058729133118800657482590702361924980889406832887862487531047665756786206667376386492479887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G013082F00AtanPositive.lo) = N3.frac (1718138589899) 1099511627776 := root129_rdn_cert (1718138589899 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1718138589901 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4608215545677330542867801015435941907577583812623860675638668118668467127963676034973370316194927789596990787911064517204506808377300422425660708375539812479958208555059062249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1108564377272555805818727603947841813923904228591362530709593961537203761749252543643562023940980941818383619376283237797389482441913295102193393545677104825878453218101428223 rfl
  have hInt17 : (4608215545677330542867801015435941907577583812623860675638668118668467127963676034973370316194927789596990787911064517204506808377300422425660708375539812479958208555059062249 : Int) * 1099511627776 ≤ (1718138589901 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1840433221381078404876154993924142262308068590688834538135903231980603175431718762850776002235426113358850194354235630174814343980274855499550276959591733574121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G013082F00AtanPositive.hi) = N3.frac (1718138589901) 1099511627776 := root129_rup_cert (1718138589901 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G013082F00AtanValue.lo = N3.frac (1718138589899) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G013082F00AtanValue.hi = N3.frac (1718138589901) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1718138589899 : Int) * 1099511627776 = (1718138589899 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G013082F00AtanPositive.lo) = q11EdgeS000G013082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1718138589901 : Int) * 1099511627776 = (1718138589901 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G013082F00AtanPositive.hi) = q11EdgeS000G013082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G013082F00 : EV := ⟨⟨((127178581647 : Rat) / 549755813888), ((7948661353 : Rat) / 34359738368)⟩, ⟨((586509283335 : Rat) / 549755813888), ((2346037133341 : Rat) / 2199023255552)⟩, ⟨((1718138589899 : Rat) / 1099511627776), ((1718138589901 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G013082F00AtU_exact : edge q11EdgeS000G013082F00U q11EdgeS000G013082Y = q11EdgeS000G013082F00 := by
  refine q11Edge082_exact q11EdgeS000G013082F00U q11EdgeS000G013082Y q11EdgeS000G013082F00LogArgument q11EdgeS000G013082F00AtanArgument q11EdgeS000G013082F00LogValue q11EdgeS000G013082F00AtanValue q11EdgeS000G013082F00
    q11EdgeS000G013082F00LogArgument_exact q11EdgeS000G013082F00AtanArgument_exact q11EdgeS000G013082F00LogValue_exact q11EdgeS000G013082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G013082F00U = N3.frac (36330468822250444581) (12501340258005845000) := rfl
  have hBridge5 : q11EdgeS000G013082Y = N3.frac (59280886500000) (2500268051601169) := rfl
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
  have hInt17 : 0 < (12501340258005845000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12501340258005844999 rfl
  have hInt18 : (0 : Int) * 12501340258005845000 ≤ (36330468822250444581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36330468822250444581 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G013082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (2500268051601169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2500268051601168 rfl
  have hInt22 : (0 : Int) * 2500268051601169 ≤ (59280886500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59280886500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G013082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G013082F00LogValue.lo = N3.frac (586509283335) (274877906944) := rfl
  have hBridge25 : q11EdgeS000G013082F00LogValue.hi = N3.frac (2346037133341) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (586509283335 : Int) * (549755813888 : Int) = (586509283335 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082F00LogValue.lo) = N3.frac (586509283335) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2346037133341 : Int) * (2199023255552 : Int) = (2346037133341 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082F00LogValue.hi) = N3.frac (2346037133341) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G013082F00AtanValue.lo = N3.frac (1718138589899) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G013082F00AtanValue.hi = N3.frac (1718138589901) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((586509283335 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (36753469447 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082F00LogValue.lo) - (1 : Rat)) = N3.frac (36753469447) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (12501340258005845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (404275558131224895637422080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (36330468822250444581 : Int) * (36753469447 : Int) * (404275558131224895637422080000 : Int) = (78545339756103987569997071571 : Int) * 12501340258005845000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS000G013082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082F00LogValue.lo) - (1 : Rat))) = N3.frac (78545339756103987569997071571) (404275558131224895637422080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (2500268051601169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (85908556102885290322952192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (59280886500000 : Int) * (1718138589899 : Int) * (85908556102885290322952192 : Int) = (3182899335596020795734375 : Int) * 2500268051601169 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G013082Y * q11EdgeS000G013082F00AtanValue.lo) = N3.frac (3182899335596020795734375) (85908556102885290322952192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (404275558131224895637422080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (85908556102885290322952192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (6872684488230823225836175360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((78545339756103987569997071571 : Int) * 85908556102885290322952192 + (3182899335596020795734375 : Int) * 404275558131224895637422080000) * (6872684488230823225836175360000 : Int) = (1589902722701449452348700216707 : Int) * 404275558131224895637422080000 * 85908556102885290322952192 := rfl
  have hBridge57 : ((q11EdgeS000G013082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G013082Y * q11EdgeS000G013082F00AtanValue.lo)) = N3.frac (1589902722701449452348700216707) (6872684488230823225836175360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2346037133341 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (147013877789 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082F00LogValue.hi) - (1 : Rat)) = N3.frac (147013877789) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (12501340258005845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (27490737952923292903344701440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (36330468822250444581 : Int) * (147013877789 : Int) * (27490737952923292903344701440000 : Int) = (5341083103451401623582051311409 : Int) * 12501340258005845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G013082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082F00LogValue.hi) - (1 : Rat))) = N3.frac (5341083103451401623582051311409) (27490737952923292903344701440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (2500268051601169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (85908556102885290322952192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (59280886500000 : Int) * (1718138589901 : Int) * (85908556102885290322952192 : Int) = (3182899335599725851140625 : Int) * 2500268051601169 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G013082Y * q11EdgeS000G013082F00AtanValue.hi) = N3.frac (3182899335599725851140625) (85908556102885290322952192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (27490737952923292903344701440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (85908556102885290322952192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (27490737952923292903344701440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((5341083103451401623582051311409 : Int) * 85908556102885290322952192 + (3182899335599725851140625 : Int) * 27490737952923292903344701440000) * (27490737952923292903344701440000 : Int) = (6359610890843313895947051311409 : Int) * 27490737952923292903344701440000 * 85908556102885290322952192 := rfl
  have hBridge77 : ((q11EdgeS000G013082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G013082Y * q11EdgeS000G013082F00AtanValue.hi)) = N3.frac (6359610890843313895947051311409) (27490737952923292903344701440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (6872684488230823225836175360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (254357163294 : Int) * 6872684488230823225836175360000 ≤ (1589902722701449452348700216707 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1896711008443225893418284613632 rfl
  have hInt80 : (1589902722701449452348700216707 : Int) * 1099511627776 < ((254357163294 : Int)+1) * 6872684488230823225836175360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4975973479787597332417890746367 rfl
  have hBridge81 : (rdn ((q11EdgeS000G013082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G013082Y * q11EdgeS000G013082F00AtanValue.lo))) = N3.frac (254357163294) 1099511627776 := root129_rdn_cert (254357163294 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (27490737952923292903344701440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((254357163296 : Int)-1) * 27490737952923292903344701440000 < (6359610890843313895947051311409 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21345479473699800667603425296383 rfl
  have hInt84 : (6359610890843313895947051311409 : Int) * 1099511627776 ≤ (254357163296 : Int) * 27490737952923292903344701440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6145258479223492235741276143616 rfl
  have hBridge85 : (rup ((q11EdgeS000G013082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G013082Y * q11EdgeS000G013082F00AtanValue.hi))) = N3.frac (254357163296) 1099511627776 := root129_rup_cert (254357163296 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G013082F00.g.lo = N3.frac (127178581647) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (254357163294 : Int) * 549755813888 = (127178581647 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G013082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G013082Y * q11EdgeS000G013082F00AtanValue.lo))) = q11EdgeS000G013082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G013082F00.g.hi = N3.frac (7948661353) (34359738368) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (254357163296 : Int) * 34359738368 = (7948661353 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G013082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G013082Y * q11EdgeS000G013082F00AtanValue.hi))) = q11EdgeS000G013082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G013082F00.l.lo = N3.frac (586509283335) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (586509283335 : Int) * 549755813888 = (586509283335 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082F00LogValue.lo) = q11EdgeS000G013082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G013082F00.l.hi = N3.frac (2346037133341) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2346037133341 : Int) * 2199023255552 = (2346037133341 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082F00LogValue.hi) = q11EdgeS000G013082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G013082F00.a.lo = N3.frac (1718138589899) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1718138589899 : Int) * 1099511627776 = (1718138589899 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G013082F00AtanValue.lo = q11EdgeS000G013082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G013082F00.a.hi = N3.frac (1718138589901) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1718138589901 : Int) * 1099511627776 = (1718138589901 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G013082F00AtanValue.hi = q11EdgeS000G013082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G013082F00_exact : edge (q11EdgeS000G013082X + frequencyEdge 0) q11EdgeS000G013082Y = q11EdgeS000G013082F00 := by
  rw [q11EdgeS000G013082F00U_exact]
  exact q11EdgeS000G013082F00AtU_exact

end Li2Lean.P0.Q11Data
end
