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
def q11EdgeS000G013082F03U : Rat := ((73834489596267979581 : Rat) / 12501340258005845000)
def q11EdgeS000G013082F03LogArgument : Rat := ((5451619709529010161442891691607832935561 : Rat) / 156283508246437647231616054164025000000)
def q11EdgeS000G013082F03AtanArgument : Rat := ((24611496532089326527 : Rat) / 98801477500000000)
theorem q11EdgeS000G013082F03U_exact : q11EdgeS000G013082X + frequencyEdge 3 = q11EdgeS000G013082F03U := by
  have hBridge1 : q11EdgeS000G013082X = N3.frac (30079798693247522081) (12501340258005845000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (12501340258005845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12501340258005845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((30079798693247522081 : Int) * 2 + (7 : Int) * 12501340258005845000) * (12501340258005845000 : Int) = (73834489596267979581 : Int) * 12501340258005845000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G013082X + frequencyEdge 3) = N3.frac (73834489596267979581) (12501340258005845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G013082F03U = N3.frac (73834489596267979581) (12501340258005845000) := rfl
  have hInt9 : (12501340258005845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12501340258005845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (73834489596267979581 : Int) * 12501340258005845000 = (73834489596267979581 : Int) * 12501340258005845000 := rfl
  have hBridge12 : (q11EdgeS000G013082X + frequencyEdge 3) = q11EdgeS000G013082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G013082F03LogArgument_exact : q11EdgeS000G013082F03U ^ 2 + q11EdgeS000G013082Y ^ 2 = q11EdgeS000G013082F03LogArgument := by
  have hBridge1 : q11EdgeS000G013082F03U = N3.frac (73834489596267979581) (12501340258005845000) := rfl
  have hInt2 : (12501340258005845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (12501340258005845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (156283508246437647231616054164025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (73834489596267979581 : Int) * (73834489596267979581 : Int) * (156283508246437647231616054164025000000 : Int) = (5451531853941404514386641691607832935561 : Int) * 12501340258005845000 * 12501340258005845000 := rfl
  have hBridge6 : (q11EdgeS000G013082F03U * q11EdgeS000G013082F03U) = N3.frac (5451531853941404514386641691607832935561) (156283508246437647231616054164025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082F03U ^ 2) = (q11EdgeS000G013082F03U * q11EdgeS000G013082F03U) := pow_two q11EdgeS000G013082F03U
  have hBridge8 : (q11EdgeS000G013082F03U ^ 2) = N3.frac (5451531853941404514386641691607832935561) (156283508246437647231616054164025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((5451531853941404514386641691607832935561 : Int) * 6251340329857505889264642166561 + (3514223504225882250000000000 : Int) * 156283508246437647231616054164025000000) * (156283508246437647231616054164025000000 : Int) = (5451619709529010161442891691607832935561 : Int) * 156283508246437647231616054164025000000 * 6251340329857505889264642166561 := rfl
  have hBridge21 : ((q11EdgeS000G013082F03U ^ 2) + (q11EdgeS000G013082Y ^ 2)) = N3.frac (5451619709529010161442891691607832935561) (156283508246437647231616054164025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G013082F03LogArgument = N3.frac (5451619709529010161442891691607832935561) (156283508246437647231616054164025000000) := rfl
  have hInt23 : (156283508246437647231616054164025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (156283508246437647231616054164025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5451619709529010161442891691607832935561 : Int) * 156283508246437647231616054164025000000 = (5451619709529010161442891691607832935561 : Int) * 156283508246437647231616054164025000000 := rfl
  have hBridge26 : ((q11EdgeS000G013082F03U ^ 2) + (q11EdgeS000G013082Y ^ 2)) = q11EdgeS000G013082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G013082F03AtanArgument_exact : q11EdgeS000G013082F03U / q11EdgeS000G013082Y = q11EdgeS000G013082F03AtanArgument := by
  have hBridge1 : q11EdgeS000G013082F03U = N3.frac (73834489596267979581) (12501340258005845000) := rfl
  have hBridge2 : q11EdgeS000G013082Y = N3.frac (59280886500000) (2500268051601169) := rfl
  have hInt3 : (12501340258005845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2500268051601169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (98801477500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (59280886500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (73834489596267979581 : Int) * 2500268051601169 * (98801477500000000 : Int) = (24611496532089326527 : Int) * 12501340258005845000 * (59280886500000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G013082F03U / q11EdgeS000G013082Y) = N3.frac (24611496532089326527) (98801477500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G013082F03AtanArgument = N3.frac (24611496532089326527) (98801477500000000) := rfl
  have hInt10 : (98801477500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (98801477500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24611496532089326527 : Int) * 98801477500000000 = (24611496532089326527 : Int) * 98801477500000000 := rfl
  have hBridge13 : (q11EdgeS000G013082F03U / q11EdgeS000G013082Y) = q11EdgeS000G013082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G013082F03LogK : Int := 5
def q11EdgeS000G013082F03LogDown : Rat := ((1198566816185 : Rat) / 1099511627776)
def q11EdgeS000G013082F03LogUp : Rat := ((599283408093 : Rat) / 549755813888)
def q11EdgeS000G013082F03LogY : Rat := ((99055188409 : Rat) / 2298078443961)
theorem q11EdgeS000G013082F03LogK_exact : logRed q11EdgeS000G013082F03LogArgument = q11EdgeS000G013082F03LogK := by
  have hBridge1 : q11EdgeS000G013082F03LogArgument = N3.frac (5451619709529010161442891691607832935561) (156283508246437647231616054164025000000) := rfl
  have hInt2 : (156283508246437647231616054164025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (67330014825638837232490647729409322041 : Int) * 5451619709529010161442891691607832935561 + (-2348665191771441562409810624326224707354 : Int) * 156283508246437647231616054164025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G013082F03LogArgument.num = (5451619709529010161442891691607832935561 : Int) ∧ q11EdgeS000G013082F03LogArgument.den = (156283508246437647231616054164025000000 : Nat) := N3.canonical hInt2 (67330014825638837232490647729409322041) (-2348665191771441562409810624326224707354) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 132 ≤ 5451619709529010161442891691607832935561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (5451619709529010161442891691607832935561 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 5451619709529010161442891691607832935561 = 132 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 126 ≤ 156283508246437647231616054164025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (156283508246437647231616054164025000000 : Nat) < 2 ^ (126 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 156283508246437647231616054164025000000 = 126 := N3.log2 hInt8 hInt9
  have hBridge11 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt12 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt13 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge14 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (6 : Int) = (64 : Rat) := hBridge14
  have hBridge16 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge15.trans hBridge11
  have hInt17 : (156283508246437647231616054164025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (10002144527772009422823427466497600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5451619709529010161442891691607832935561 : Int) * 1 * (10002144527772009422823427466497600000000 : Int) = (5451619709529010161442891691607832935561 : Int) * 156283508246437647231616054164025000000 * (64 : Int) := rfl
  have hBridge22 : (q11EdgeS000G013082F03LogArgument / pow2z (6 : Int)) = N3.frac (5451619709529010161442891691607832935561) (10002144527772009422823427466497600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (10002144527772009422823427466497600000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10002144527772009422823427466497599999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (5451619709529010161442891691607832935561 : Int) * 3 ≤ (4 : Int) * 10002144527772009422823427466497600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23653718982501007206965034791166901193317 rfl
  have hBridge42 : (q11EdgeS000G013082F03LogArgument / pow2z (6 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (10002144527772009422823427466497600000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10002144527772009422823427466497599999999 rfl
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : (5451619709529010161442891691607832935561 : Int) * 3 < (2 : Int) * 10002144527772009422823427466497600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3649429926956988361318179858171701193316 rfl
  have hBridge46 : (q11EdgeS000G013082F03LogArgument / pow2z (6 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (132 : Int) - 126 = 6 := rfl
  have he : (Nat.log2 q11EdgeS000G013082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G013082F03LogArgument.den : Int) = 6 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 5451619709529010161442891691607832935561 : Int) - (Nat.log2 156283508246437647231616054164025000000 : Int)) = 6
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS000G013082F03LogArgument 6 he hBridge42 hBridge46
theorem q11EdgeS000G013082F03LogDown_exact : rdn (q11EdgeS000G013082F03LogArgument / pow2z q11EdgeS000G013082F03LogK) = q11EdgeS000G013082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G013082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G013082F03LogK]
  have hBridge8 : pow2z q11EdgeS000G013082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082F03LogArgument = N3.frac (5451619709529010161442891691607832935561) (156283508246437647231616054164025000000) := rfl
  have hInt10 : (156283508246437647231616054164025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5001072263886004711411713733248800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5451619709529010161442891691607832935561 : Int) * 1 * (5001072263886004711411713733248800000000 : Int) = (5451619709529010161442891691607832935561 : Int) * 156283508246437647231616054164025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G013082F03LogArgument / pow2z q11EdgeS000G013082F03LogK) = N3.frac (5451619709529010161442891691607832935561) (5001072263886004711411713733248800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (5001072263886004711411713733248800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1198566816185 : Int) * 5001072263886004711411713733248800000000 ≤ (5451619709529010161442891691607832935561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3007438165470930729539997138711625742336 rfl
  have hInt18 : (5451619709529010161442891691607832935561 : Int) * 1099511627776 < ((1198566816185 : Int)+1) * 5001072263886004711411713733248800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1993634098415073981871716594537174257663 rfl
  have hBridge19 : (rdn (q11EdgeS000G013082F03LogArgument / pow2z q11EdgeS000G013082F03LogK)) = N3.frac (1198566816185) 1099511627776 := root129_rdn_cert (1198566816185 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G013082F03LogDown = N3.frac (1198566816185) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1198566816185 : Int) * 1099511627776 = (1198566816185 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G013082F03LogArgument / pow2z q11EdgeS000G013082F03LogK)) = q11EdgeS000G013082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G013082F03LogUp_exact : rup (q11EdgeS000G013082F03LogArgument / pow2z q11EdgeS000G013082F03LogK) = q11EdgeS000G013082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G013082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G013082F03LogK]
  have hBridge8 : pow2z q11EdgeS000G013082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082F03LogArgument = N3.frac (5451619709529010161442891691607832935561) (156283508246437647231616054164025000000) := rfl
  have hInt10 : (156283508246437647231616054164025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5001072263886004711411713733248800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5451619709529010161442891691607832935561 : Int) * 1 * (5001072263886004711411713733248800000000 : Int) = (5451619709529010161442891691607832935561 : Int) * 156283508246437647231616054164025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G013082F03LogArgument / pow2z q11EdgeS000G013082F03LogK) = N3.frac (5451619709529010161442891691607832935561) (5001072263886004711411713733248800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (5001072263886004711411713733248800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1198566816186 : Int)-1) * 5001072263886004711411713733248800000000 < (5451619709529010161442891691607832935561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3007438165470930729539997138711625742335 rfl
  have hInt18 : (5451619709529010161442891691607832935561 : Int) * 1099511627776 ≤ (1198566816186 : Int) * 5001072263886004711411713733248800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1993634098415073981871716594537174257664 rfl
  have hBridge19 : (rup (q11EdgeS000G013082F03LogArgument / pow2z q11EdgeS000G013082F03LogK)) = N3.frac (1198566816186) 1099511627776 := root129_rup_cert (1198566816186 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G013082F03LogUp = N3.frac (599283408093) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1198566816186 : Int) * 549755813888 = (599283408093 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G013082F03LogArgument / pow2z q11EdgeS000G013082F03LogK)) = q11EdgeS000G013082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G013082F03LogY_exact : logCoordinate q11EdgeS000G013082F03LogDown = q11EdgeS000G013082F03LogY := by
  have hBridge1 : q11EdgeS000G013082F03LogDown = N3.frac (1198566816185) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1198566816185 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (99055188409 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G013082F03LogDown - (1 : Rat)) = N3.frac (99055188409) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1198566816185 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2298078443961 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G013082F03LogDown + (1 : Rat)) = N3.frac (2298078443961) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2298078443961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2298078443961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (99055188409 : Int) * 1099511627776 * (2298078443961 : Int) = (99055188409 : Int) * 1099511627776 * (2298078443961 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G013082F03LogDown - (1 : Rat)) / (q11EdgeS000G013082F03LogDown + (1 : Rat))) = N3.frac (99055188409) (2298078443961) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G013082F03LogDown = ((q11EdgeS000G013082F03LogDown - (1 : Rat)) / (q11EdgeS000G013082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G013082F03LogDown = N3.frac (99055188409) (2298078443961) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G013082F03LogY = N3.frac (99055188409) (2298078443961) := rfl
  have hInt23 : (2298078443961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2298078443961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (99055188409 : Int) * 2298078443961 = (99055188409 : Int) * 2298078443961 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G013082F03LogDown = q11EdgeS000G013082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G013082F03LogH0 : Rat := ((1582626367483815739486164386305107198584373976655594022390323984866527193436218485079113741717525560479306640940225787895973452 : Rat) / 1581645755434723458186907284852879174169516906901356227429362207250788294941116065971215720991447369290798893270445489664166385)
def q11EdgeS000G013082F03LogH1 : Rat := ((99940787800035338456519318309066671422873698670902966533389623935842219522660245803658487895443420107 : Rat) / 299488066518846768659421051068857383146360587994018735709232110549687437661286081062155110893819205185)
def q11EdgeS000G013082F03LogH2 : Rat := ((11356816627285775342018594191998250477818719908589926918265869078654527597152 : Rat) / 56708717283248155131174451912132113915191972097991242676212650050647833987985)
def q11EdgeS000G013082F03LogH3 : Rat := ((307241696533316698373591785537917497189290455094231 : Rat) / 2147583810795341285591670675216580312378294002246957)
def q11EdgeS000G013082F03LogH4 : Rat := ((6464568583748555953625140 : Rat) / 58092809880580321191064731)
def q11EdgeS000G013082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G013082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G013082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G013082F03LogP1 : Rat := ((9811930350742487951281 : Rat) / 5281164534598211017369521)
def q11EdgeS000G013082F03LogP2 : Rat := ((96273977207821602627918018914497456629540961 : Rat) / 27890698841497938773917800976838705355562259769441)
def q11EdgeS000G013082F03LogP3 : Rat := ((944633558952115308309217717603168585299451085886619369516361921041 : Rat) / 147295369566878325016037537434109386792706421033743487470682207923760607761)
def q11EdgeS000G013082F03LogP4 : Rat := ((9268678687412153426196456340556047837457211400604425781309283143769746960912253576803521 : Rat) / 777891081867134464050444288490538657523014514270178534309693793635551786133210600161441846477452481)
def q11EdgeS000G013082F03LogP5 : Rat := ((90943629724299353411052013031428873356919901759144409053285114678563541000839550957330038831811960691957260401 : Rat) / 4108170793336944047238720220397088764076667290652873317998343395456592973873028742782378496081681478677399722780377895231601)
def q11EdgeS000G013082F03LogP6 : Rat := ((892332560698539507535330153868997454575705305032416880164305904103227195910066749924292365471838305388414681454628119759151918523681 : Rat) / 21695925895843265444029395361405200343793494300272753115310219126279789358343215527633060439059447696157401119969433736177018268551277504972093433121)
theorem q11EdgeS000G013082F03LogH6_exact : hsum (q11EdgeS000G013082F03LogY ^ 2) 6 0 = q11EdgeS000G013082F03LogH6 := by
  have hBridge1 : q11EdgeS000G013082F03LogY = N3.frac (99055188409) (2298078443961) := rfl
  have hInt2 : (2298078443961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2298078443961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5281164534598211017369521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (99055188409 : Int) * (99055188409 : Int) * (5281164534598211017369521 : Int) = (9811930350742487951281 : Int) * 2298078443961 * 2298078443961 := rfl
  have hBridge6 : (q11EdgeS000G013082F03LogY * q11EdgeS000G013082F03LogY) = N3.frac (9811930350742487951281) (5281164534598211017369521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082F03LogY ^ 2) = (q11EdgeS000G013082F03LogY * q11EdgeS000G013082F03LogY) := pow_two q11EdgeS000G013082F03LogY
  have hBridge8 : (q11EdgeS000G013082F03LogY ^ 2) = N3.frac (9811930350742487951281) (5281164534598211017369521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G013082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G013082F03LogH5_exact : hsum (q11EdgeS000G013082F03LogY ^ 2) 5 1 = q11EdgeS000G013082F03LogH5 := by
  have hBridge1 : q11EdgeS000G013082F03LogY = N3.frac (99055188409) (2298078443961) := rfl
  have hInt2 : (2298078443961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2298078443961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5281164534598211017369521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (99055188409 : Int) * (99055188409 : Int) * (5281164534598211017369521 : Int) = (9811930350742487951281 : Int) * 2298078443961 * 2298078443961 := rfl
  have hBridge6 : (q11EdgeS000G013082F03LogY * q11EdgeS000G013082F03LogY) = N3.frac (9811930350742487951281) (5281164534598211017369521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082F03LogY ^ 2) = (q11EdgeS000G013082F03LogY * q11EdgeS000G013082F03LogY) := pow_two q11EdgeS000G013082F03LogY
  have hBridge8 : (q11EdgeS000G013082F03LogY ^ 2) = N3.frac (9811930350742487951281) (5281164534598211017369521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G013082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5281164534598211017369521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9811930350742487951281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5281164534598211017369521 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G013082F03LogY ^ 2) * q11EdgeS000G013082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G013082F03LogY ^ 2) * q11EdgeS000G013082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G013082F03LogY ^ 2) * q11EdgeS000G013082F03LogH6)) = q11EdgeS000G013082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G013082F03LogY ^ 2) 5 0 q11EdgeS000G013082F03LogH6 q11EdgeS000G013082F03LogH5 q11EdgeS000G013082F03LogH6_exact hBridge32
theorem q11EdgeS000G013082F03LogH4_exact : hsum (q11EdgeS000G013082F03LogY ^ 2) 4 2 = q11EdgeS000G013082F03LogH4 := by
  have hBridge1 : q11EdgeS000G013082F03LogY = N3.frac (99055188409) (2298078443961) := rfl
  have hInt2 : (2298078443961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2298078443961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5281164534598211017369521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (99055188409 : Int) * (99055188409 : Int) * (5281164534598211017369521 : Int) = (9811930350742487951281 : Int) * 2298078443961 * 2298078443961 := rfl
  have hBridge6 : (q11EdgeS000G013082F03LogY * q11EdgeS000G013082F03LogY) = N3.frac (9811930350742487951281) (5281164534598211017369521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082F03LogY ^ 2) = (q11EdgeS000G013082F03LogY * q11EdgeS000G013082F03LogY) := pow_two q11EdgeS000G013082F03LogY
  have hBridge8 : (q11EdgeS000G013082F03LogY ^ 2) = N3.frac (9811930350742487951281) (5281164534598211017369521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082F03LogH4 = N3.frac (6464568583748555953625140) (58092809880580321191064731) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G013082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5281164534598211017369521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (58092809880580321191064731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9811930350742487951281 : Int) * (1 : Int) * (58092809880580321191064731 : Int) = (9811930350742487951281 : Int) * 5281164534598211017369521 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G013082F03LogY ^ 2) * q11EdgeS000G013082F03LogH5) = N3.frac (9811930350742487951281) (58092809880580321191064731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (58092809880580321191064731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (58092809880580321191064731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 58092809880580321191064731 + (9811930350742487951281 : Int) * 9) * (58092809880580321191064731 : Int) = (6464568583748555953625140 : Int) * 9 * 58092809880580321191064731 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G013082F03LogY ^ 2) * q11EdgeS000G013082F03LogH5)) = N3.frac (6464568583748555953625140) (58092809880580321191064731) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (58092809880580321191064731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (58092809880580321191064731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6464568583748555953625140 : Int) * 58092809880580321191064731 = (6464568583748555953625140 : Int) * 58092809880580321191064731 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G013082F03LogY ^ 2) * q11EdgeS000G013082F03LogH5)) = q11EdgeS000G013082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G013082F03LogY ^ 2) 4 1 q11EdgeS000G013082F03LogH5 q11EdgeS000G013082F03LogH4 q11EdgeS000G013082F03LogH5_exact hBridge32
theorem q11EdgeS000G013082F03LogH3_exact : hsum (q11EdgeS000G013082F03LogY ^ 2) 3 3 = q11EdgeS000G013082F03LogH3 := by
  have hBridge1 : q11EdgeS000G013082F03LogY = N3.frac (99055188409) (2298078443961) := rfl
  have hInt2 : (2298078443961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2298078443961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5281164534598211017369521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (99055188409 : Int) * (99055188409 : Int) * (5281164534598211017369521 : Int) = (9811930350742487951281 : Int) * 2298078443961 * 2298078443961 := rfl
  have hBridge6 : (q11EdgeS000G013082F03LogY * q11EdgeS000G013082F03LogY) = N3.frac (9811930350742487951281) (5281164534598211017369521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082F03LogY ^ 2) = (q11EdgeS000G013082F03LogY * q11EdgeS000G013082F03LogY) := pow_two q11EdgeS000G013082F03LogY
  have hBridge8 : (q11EdgeS000G013082F03LogY ^ 2) = N3.frac (9811930350742487951281) (5281164534598211017369521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082F03LogH3 = N3.frac (307241696533316698373591785537917497189290455094231) (2147583810795341285591670675216580312378294002246957) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G013082F03LogH4 = N3.frac (6464568583748555953625140) (58092809880580321191064731) := rfl
  have hInt19 : (5281164534598211017369521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (58092809880580321191064731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (306797687256477326513095810745225758911184857463851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9811930350742487951281 : Int) * (6464568583748555953625140 : Int) * (306797687256477326513095810745225758911184857463851 : Int) = (63429896691338837213710684670248325443656804340 : Int) * 5281164534598211017369521 * 58092809880580321191064731 := rfl
  have hBridge23 : ((q11EdgeS000G013082F03LogY ^ 2) * q11EdgeS000G013082F03LogH4) = N3.frac (63429896691338837213710684670248325443656804340) (306797687256477326513095810745225758911184857463851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (306797687256477326513095810745225758911184857463851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2147583810795341285591670675216580312378294002246957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 306797687256477326513095810745225758911184857463851 + (63429896691338837213710684670248325443656804340 : Int) * 7) * (2147583810795341285591670675216580312378294002246957 : Int) = (307241696533316698373591785537917497189290455094231 : Int) * 7 * 306797687256477326513095810745225758911184857463851 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G013082F03LogY ^ 2) * q11EdgeS000G013082F03LogH4)) = N3.frac (307241696533316698373591785537917497189290455094231) (2147583810795341285591670675216580312378294002246957) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2147583810795341285591670675216580312378294002246957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2147583810795341285591670675216580312378294002246957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (307241696533316698373591785537917497189290455094231 : Int) * 2147583810795341285591670675216580312378294002246957 = (307241696533316698373591785537917497189290455094231 : Int) * 2147583810795341285591670675216580312378294002246957 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G013082F03LogY ^ 2) * q11EdgeS000G013082F03LogH4)) = q11EdgeS000G013082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G013082F03LogY ^ 2) 3 2 q11EdgeS000G013082F03LogH4 q11EdgeS000G013082F03LogH3 q11EdgeS000G013082F03LogH4_exact hBridge32
theorem q11EdgeS000G013082F03LogH2_exact : hsum (q11EdgeS000G013082F03LogY ^ 2) 2 4 = q11EdgeS000G013082F03LogH2 := by
  have hBridge1 : q11EdgeS000G013082F03LogY = N3.frac (99055188409) (2298078443961) := rfl
  have hInt2 : (2298078443961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2298078443961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5281164534598211017369521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (99055188409 : Int) * (99055188409 : Int) * (5281164534598211017369521 : Int) = (9811930350742487951281 : Int) * 2298078443961 * 2298078443961 := rfl
  have hBridge6 : (q11EdgeS000G013082F03LogY * q11EdgeS000G013082F03LogY) = N3.frac (9811930350742487951281) (5281164534598211017369521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082F03LogY ^ 2) = (q11EdgeS000G013082F03LogY * q11EdgeS000G013082F03LogY) := pow_two q11EdgeS000G013082F03LogY
  have hBridge8 : (q11EdgeS000G013082F03LogY ^ 2) = N3.frac (9811930350742487951281) (5281164534598211017369521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082F03LogH2 = N3.frac (11356816627285775342018594191998250477818719908589926918265869078654527597152) (56708717283248155131174451912132113915191972097991242676212650050647833987985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G013082F03LogH3 = N3.frac (307241696533316698373591785537917497189290455094231) (2147583810795341285591670675216580312378294002246957) := rfl
  have hInt19 : (5281164534598211017369521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2147583810795341285591670675216580312378294002246957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11341743456649631026234890382426422783038394419598248535242530010129566797597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9811930350742487951281 : Int) * (307241696533316698373591785537917497189290455094231 : Int) * (11341743456649631026234890382426422783038394419598248535242530010129566797597 : Int) = (3014634127228863156740761914365538956065097798335676604667813704992159911 : Int) * 5281164534598211017369521 * 2147583810795341285591670675216580312378294002246957 := rfl
  have hBridge23 : ((q11EdgeS000G013082F03LogY ^ 2) * q11EdgeS000G013082F03LogH3) = N3.frac (3014634127228863156740761914365538956065097798335676604667813704992159911) (11341743456649631026234890382426422783038394419598248535242530010129566797597) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11341743456649631026234890382426422783038394419598248535242530010129566797597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (56708717283248155131174451912132113915191972097991242676212650050647833987985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11341743456649631026234890382426422783038394419598248535242530010129566797597 + (3014634127228863156740761914365538956065097798335676604667813704992159911 : Int) * 5) * (56708717283248155131174451912132113915191972097991242676212650050647833987985 : Int) = (11356816627285775342018594191998250477818719908589926918265869078654527597152 : Int) * 5 * 11341743456649631026234890382426422783038394419598248535242530010129566797597 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G013082F03LogY ^ 2) * q11EdgeS000G013082F03LogH3)) = N3.frac (11356816627285775342018594191998250477818719908589926918265869078654527597152) (56708717283248155131174451912132113915191972097991242676212650050647833987985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (56708717283248155131174451912132113915191972097991242676212650050647833987985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (56708717283248155131174451912132113915191972097991242676212650050647833987985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11356816627285775342018594191998250477818719908589926918265869078654527597152 : Int) * 56708717283248155131174451912132113915191972097991242676212650050647833987985 = (11356816627285775342018594191998250477818719908589926918265869078654527597152 : Int) * 56708717283248155131174451912132113915191972097991242676212650050647833987985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G013082F03LogY ^ 2) * q11EdgeS000G013082F03LogH3)) = q11EdgeS000G013082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G013082F03LogY ^ 2) 2 3 q11EdgeS000G013082F03LogH3 q11EdgeS000G013082F03LogH2 q11EdgeS000G013082F03LogH3_exact hBridge32
theorem q11EdgeS000G013082F03LogH1_exact : hsum (q11EdgeS000G013082F03LogY ^ 2) 1 5 = q11EdgeS000G013082F03LogH1 := by
  have hBridge1 : q11EdgeS000G013082F03LogY = N3.frac (99055188409) (2298078443961) := rfl
  have hInt2 : (2298078443961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2298078443961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5281164534598211017369521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (99055188409 : Int) * (99055188409 : Int) * (5281164534598211017369521 : Int) = (9811930350742487951281 : Int) * 2298078443961 * 2298078443961 := rfl
  have hBridge6 : (q11EdgeS000G013082F03LogY * q11EdgeS000G013082F03LogY) = N3.frac (9811930350742487951281) (5281164534598211017369521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082F03LogY ^ 2) = (q11EdgeS000G013082F03LogY * q11EdgeS000G013082F03LogY) := pow_two q11EdgeS000G013082F03LogY
  have hBridge8 : (q11EdgeS000G013082F03LogY ^ 2) = N3.frac (9811930350742487951281) (5281164534598211017369521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082F03LogH1 = N3.frac (99940787800035338456519318309066671422873698670902966533389623935842219522660245803658487895443420107) (299488066518846768659421051068857383146360587994018735709232110549687437661286081062155110893819205185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G013082F03LogH2 = N3.frac (11356816627285775342018594191998250477818719908589926918265869078654527597152) (56708717283248155131174451912132113915191972097991242676212650050647833987985) := rfl
  have hInt19 : (5281164534598211017369521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (56708717283248155131174451912132113915191972097991242676212650050647833987985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (299488066518846768659421051068857383146360587994018735709232110549687437661286081062155110893819205185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9811930350742487951281 : Int) * (11356816627285775342018594191998250477818719908589926918265869078654527597152 : Int) * (299488066518846768659421051068857383146360587994018735709232110549687437661286081062155110893819205185 : Int) = (111432293753082236712301286114210374086836006230054630312253752613073635564885449606784264170351712 : Int) * 5281164534598211017369521 * 56708717283248155131174451912132113915191972097991242676212650050647833987985 := rfl
  have hBridge23 : ((q11EdgeS000G013082F03LogY ^ 2) * q11EdgeS000G013082F03LogH2) = N3.frac (111432293753082236712301286114210374086836006230054630312253752613073635564885449606784264170351712) (299488066518846768659421051068857383146360587994018735709232110549687437661286081062155110893819205185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (299488066518846768659421051068857383146360587994018735709232110549687437661286081062155110893819205185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (299488066518846768659421051068857383146360587994018735709232110549687437661286081062155110893819205185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 299488066518846768659421051068857383146360587994018735709232110549687437661286081062155110893819205185 + (111432293753082236712301286114210374086836006230054630312253752613073635564885449606784264170351712 : Int) * 3) * (299488066518846768659421051068857383146360587994018735709232110549687437661286081062155110893819205185 : Int) = (99940787800035338456519318309066671422873698670902966533389623935842219522660245803658487895443420107 : Int) * 3 * 299488066518846768659421051068857383146360587994018735709232110549687437661286081062155110893819205185 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G013082F03LogY ^ 2) * q11EdgeS000G013082F03LogH2)) = N3.frac (99940787800035338456519318309066671422873698670902966533389623935842219522660245803658487895443420107) (299488066518846768659421051068857383146360587994018735709232110549687437661286081062155110893819205185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (299488066518846768659421051068857383146360587994018735709232110549687437661286081062155110893819205185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (299488066518846768659421051068857383146360587994018735709232110549687437661286081062155110893819205185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (99940787800035338456519318309066671422873698670902966533389623935842219522660245803658487895443420107 : Int) * 299488066518846768659421051068857383146360587994018735709232110549687437661286081062155110893819205185 = (99940787800035338456519318309066671422873698670902966533389623935842219522660245803658487895443420107 : Int) * 299488066518846768659421051068857383146360587994018735709232110549687437661286081062155110893819205185 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G013082F03LogY ^ 2) * q11EdgeS000G013082F03LogH2)) = q11EdgeS000G013082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G013082F03LogY ^ 2) 1 4 q11EdgeS000G013082F03LogH2 q11EdgeS000G013082F03LogH1 q11EdgeS000G013082F03LogH2_exact hBridge32
theorem q11EdgeS000G013082F03LogH0_exact : hsum (q11EdgeS000G013082F03LogY ^ 2) 0 6 = q11EdgeS000G013082F03LogH0 := by
  have hBridge1 : q11EdgeS000G013082F03LogY = N3.frac (99055188409) (2298078443961) := rfl
  have hInt2 : (2298078443961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2298078443961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5281164534598211017369521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (99055188409 : Int) * (99055188409 : Int) * (5281164534598211017369521 : Int) = (9811930350742487951281 : Int) * 2298078443961 * 2298078443961 := rfl
  have hBridge6 : (q11EdgeS000G013082F03LogY * q11EdgeS000G013082F03LogY) = N3.frac (9811930350742487951281) (5281164534598211017369521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082F03LogY ^ 2) = (q11EdgeS000G013082F03LogY * q11EdgeS000G013082F03LogY) := pow_two q11EdgeS000G013082F03LogY
  have hBridge8 : (q11EdgeS000G013082F03LogY ^ 2) = N3.frac (9811930350742487951281) (5281164534598211017369521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082F03LogH0 = N3.frac (1582626367483815739486164386305107198584373976655594022390323984866527193436218485079113741717525560479306640940225787895973452) (1581645755434723458186907284852879174169516906901356227429362207250788294941116065971215720991447369290798893270445489664166385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G013082F03LogH1 = N3.frac (99940787800035338456519318309066671422873698670902966533389623935842219522660245803658487895443420107) (299488066518846768659421051068857383146360587994018735709232110549687437661286081062155110893819205185) := rfl
  have hInt19 : (5281164534598211017369521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (299488066518846768659421051068857383146360587994018735709232110549687437661286081062155110893819205185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1581645755434723458186907284852879174169516906901356227429362207250788294941116065971215720991447369290798893270445489664166385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9811930350742487951281 : Int) * (99940787800035338456519318309066671422873698670902966533389623935842219522660245803658487895443420107 : Int) * (1581645755434723458186907284852879174169516906901356227429362207250788294941116065971215720991447369290798893270445489664166385 : Int) = (980612049092281299257101452228024414857069754237794960961777615738898495102419107898020726078191188507747669780298231807067 : Int) * 5281164534598211017369521 * 299488066518846768659421051068857383146360587994018735709232110549687437661286081062155110893819205185 := rfl
  have hBridge23 : ((q11EdgeS000G013082F03LogY ^ 2) * q11EdgeS000G013082F03LogH1) = N3.frac (980612049092281299257101452228024414857069754237794960961777615738898495102419107898020726078191188507747669780298231807067) (1581645755434723458186907284852879174169516906901356227429362207250788294941116065971215720991447369290798893270445489664166385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1581645755434723458186907284852879174169516906901356227429362207250788294941116065971215720991447369290798893270445489664166385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1581645755434723458186907284852879174169516906901356227429362207250788294941116065971215720991447369290798893270445489664166385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1581645755434723458186907284852879174169516906901356227429362207250788294941116065971215720991447369290798893270445489664166385 + (980612049092281299257101452228024414857069754237794960961777615738898495102419107898020726078191188507747669780298231807067 : Int) * 1) * (1581645755434723458186907284852879174169516906901356227429362207250788294941116065971215720991447369290798893270445489664166385 : Int) = (1582626367483815739486164386305107198584373976655594022390323984866527193436218485079113741717525560479306640940225787895973452 : Int) * 1 * 1581645755434723458186907284852879174169516906901356227429362207250788294941116065971215720991447369290798893270445489664166385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G013082F03LogY ^ 2) * q11EdgeS000G013082F03LogH1)) = N3.frac (1582626367483815739486164386305107198584373976655594022390323984866527193436218485079113741717525560479306640940225787895973452) (1581645755434723458186907284852879174169516906901356227429362207250788294941116065971215720991447369290798893270445489664166385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1581645755434723458186907284852879174169516906901356227429362207250788294941116065971215720991447369290798893270445489664166385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1581645755434723458186907284852879174169516906901356227429362207250788294941116065971215720991447369290798893270445489664166385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1582626367483815739486164386305107198584373976655594022390323984866527193436218485079113741717525560479306640940225787895973452 : Int) * 1581645755434723458186907284852879174169516906901356227429362207250788294941116065971215720991447369290798893270445489664166385 = (1582626367483815739486164386305107198584373976655594022390323984866527193436218485079113741717525560479306640940225787895973452 : Int) * 1581645755434723458186907284852879174169516906901356227429362207250788294941116065971215720991447369290798893270445489664166385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G013082F03LogY ^ 2) * q11EdgeS000G013082F03LogH1)) = q11EdgeS000G013082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G013082F03LogY ^ 2) 0 5 q11EdgeS000G013082F03LogH1 q11EdgeS000G013082F03LogH0 q11EdgeS000G013082F03LogH1_exact hBridge32
theorem q11EdgeS000G013082F03LogP0_exact : (q11EdgeS000G013082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G013082F03LogP0 := by
  have hBridge1 : q11EdgeS000G013082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G013082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G013082F03LogP1_exact : (q11EdgeS000G013082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G013082F03LogP1 := by
  have hBridge1 : q11EdgeS000G013082F03LogP1 = N3.frac (9811930350742487951281) (5281164534598211017369521) := rfl
  have hBridge2 : q11EdgeS000G013082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G013082F03LogY = N3.frac (99055188409) (2298078443961) := rfl
  have hInt4 : (2298078443961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2298078443961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5281164534598211017369521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (99055188409 : Int) * (99055188409 : Int) * (5281164534598211017369521 : Int) = (9811930350742487951281 : Int) * 2298078443961 * 2298078443961 := rfl
  have hBridge8 : (q11EdgeS000G013082F03LogY * q11EdgeS000G013082F03LogY) = N3.frac (9811930350742487951281) (5281164534598211017369521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082F03LogY ^ 2) = (q11EdgeS000G013082F03LogY * q11EdgeS000G013082F03LogY) := pow_two q11EdgeS000G013082F03LogY
  have hBridge10 : (q11EdgeS000G013082F03LogY ^ 2) = N3.frac (9811930350742487951281) (5281164534598211017369521) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5281164534598211017369521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5281164534598211017369521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (9811930350742487951281 : Int) * (5281164534598211017369521 : Int) = (9811930350742487951281 : Int) * 1 * 5281164534598211017369521 := rfl
  have hBridge15 : (q11EdgeS000G013082F03LogP0 * (q11EdgeS000G013082F03LogY ^ 2)) = N3.frac (9811930350742487951281) (5281164534598211017369521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5281164534598211017369521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5281164534598211017369521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9811930350742487951281 : Int) * 5281164534598211017369521 = (9811930350742487951281 : Int) * 5281164534598211017369521 := rfl
  have hBridge19 : (q11EdgeS000G013082F03LogP0 * (q11EdgeS000G013082F03LogY ^ 2)) = q11EdgeS000G013082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082F03LogY ^ 2) 0 q11EdgeS000G013082F03LogP0 q11EdgeS000G013082F03LogP1 q11EdgeS000G013082F03LogP0_exact hBridge19
theorem q11EdgeS000G013082F03LogP2_exact : (q11EdgeS000G013082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G013082F03LogP2 := by
  have hBridge1 : q11EdgeS000G013082F03LogP2 = N3.frac (96273977207821602627918018914497456629540961) (27890698841497938773917800976838705355562259769441) := rfl
  have hBridge2 : q11EdgeS000G013082F03LogP1 = N3.frac (9811930350742487951281) (5281164534598211017369521) := rfl
  have hBridge3 : q11EdgeS000G013082F03LogY = N3.frac (99055188409) (2298078443961) := rfl
  have hInt4 : (2298078443961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2298078443961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5281164534598211017369521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (99055188409 : Int) * (99055188409 : Int) * (5281164534598211017369521 : Int) = (9811930350742487951281 : Int) * 2298078443961 * 2298078443961 := rfl
  have hBridge8 : (q11EdgeS000G013082F03LogY * q11EdgeS000G013082F03LogY) = N3.frac (9811930350742487951281) (5281164534598211017369521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082F03LogY ^ 2) = (q11EdgeS000G013082F03LogY * q11EdgeS000G013082F03LogY) := pow_two q11EdgeS000G013082F03LogY
  have hBridge10 : (q11EdgeS000G013082F03LogY ^ 2) = N3.frac (9811930350742487951281) (5281164534598211017369521) := hBridge9.trans hBridge8
  have hInt11 : (5281164534598211017369521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5281164534598211017369521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (27890698841497938773917800976838705355562259769441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9811930350742487951281 : Int) * (9811930350742487951281 : Int) * (27890698841497938773917800976838705355562259769441 : Int) = (96273977207821602627918018914497456629540961 : Int) * 5281164534598211017369521 * 5281164534598211017369521 := rfl
  have hBridge15 : (q11EdgeS000G013082F03LogP1 * (q11EdgeS000G013082F03LogY ^ 2)) = N3.frac (96273977207821602627918018914497456629540961) (27890698841497938773917800976838705355562259769441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (27890698841497938773917800976838705355562259769441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (27890698841497938773917800976838705355562259769441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (96273977207821602627918018914497456629540961 : Int) * 27890698841497938773917800976838705355562259769441 = (96273977207821602627918018914497456629540961 : Int) * 27890698841497938773917800976838705355562259769441 := rfl
  have hBridge19 : (q11EdgeS000G013082F03LogP1 * (q11EdgeS000G013082F03LogY ^ 2)) = q11EdgeS000G013082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082F03LogY ^ 2) 1 q11EdgeS000G013082F03LogP1 q11EdgeS000G013082F03LogP2 q11EdgeS000G013082F03LogP1_exact hBridge19
theorem q11EdgeS000G013082F03LogP3_exact : (q11EdgeS000G013082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G013082F03LogP3 := by
  have hBridge1 : q11EdgeS000G013082F03LogP3 = N3.frac (944633558952115308309217717603168585299451085886619369516361921041) (147295369566878325016037537434109386792706421033743487470682207923760607761) := rfl
  have hBridge2 : q11EdgeS000G013082F03LogP2 = N3.frac (96273977207821602627918018914497456629540961) (27890698841497938773917800976838705355562259769441) := rfl
  have hBridge3 : q11EdgeS000G013082F03LogY = N3.frac (99055188409) (2298078443961) := rfl
  have hInt4 : (2298078443961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2298078443961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5281164534598211017369521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (99055188409 : Int) * (99055188409 : Int) * (5281164534598211017369521 : Int) = (9811930350742487951281 : Int) * 2298078443961 * 2298078443961 := rfl
  have hBridge8 : (q11EdgeS000G013082F03LogY * q11EdgeS000G013082F03LogY) = N3.frac (9811930350742487951281) (5281164534598211017369521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082F03LogY ^ 2) = (q11EdgeS000G013082F03LogY * q11EdgeS000G013082F03LogY) := pow_two q11EdgeS000G013082F03LogY
  have hBridge10 : (q11EdgeS000G013082F03LogY ^ 2) = N3.frac (9811930350742487951281) (5281164534598211017369521) := hBridge9.trans hBridge8
  have hInt11 : (27890698841497938773917800976838705355562259769441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5281164534598211017369521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (147295369566878325016037537434109386792706421033743487470682207923760607761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (96273977207821602627918018914497456629540961 : Int) * (9811930350742487951281 : Int) * (147295369566878325016037537434109386792706421033743487470682207923760607761 : Int) = (944633558952115308309217717603168585299451085886619369516361921041 : Int) * 27890698841497938773917800976838705355562259769441 * 5281164534598211017369521 := rfl
  have hBridge15 : (q11EdgeS000G013082F03LogP2 * (q11EdgeS000G013082F03LogY ^ 2)) = N3.frac (944633558952115308309217717603168585299451085886619369516361921041) (147295369566878325016037537434109386792706421033743487470682207923760607761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (147295369566878325016037537434109386792706421033743487470682207923760607761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (147295369566878325016037537434109386792706421033743487470682207923760607761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (944633558952115308309217717603168585299451085886619369516361921041 : Int) * 147295369566878325016037537434109386792706421033743487470682207923760607761 = (944633558952115308309217717603168585299451085886619369516361921041 : Int) * 147295369566878325016037537434109386792706421033743487470682207923760607761 := rfl
  have hBridge19 : (q11EdgeS000G013082F03LogP2 * (q11EdgeS000G013082F03LogY ^ 2)) = q11EdgeS000G013082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082F03LogY ^ 2) 2 q11EdgeS000G013082F03LogP2 q11EdgeS000G013082F03LogP3 q11EdgeS000G013082F03LogP2_exact hBridge19
theorem q11EdgeS000G013082F03LogP4_exact : (q11EdgeS000G013082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G013082F03LogP4 := by
  have hBridge1 : q11EdgeS000G013082F03LogP4 = N3.frac (9268678687412153426196456340556047837457211400604425781309283143769746960912253576803521) (777891081867134464050444288490538657523014514270178534309693793635551786133210600161441846477452481) := rfl
  have hBridge2 : q11EdgeS000G013082F03LogP3 = N3.frac (944633558952115308309217717603168585299451085886619369516361921041) (147295369566878325016037537434109386792706421033743487470682207923760607761) := rfl
  have hBridge3 : q11EdgeS000G013082F03LogY = N3.frac (99055188409) (2298078443961) := rfl
  have hInt4 : (2298078443961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2298078443961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5281164534598211017369521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (99055188409 : Int) * (99055188409 : Int) * (5281164534598211017369521 : Int) = (9811930350742487951281 : Int) * 2298078443961 * 2298078443961 := rfl
  have hBridge8 : (q11EdgeS000G013082F03LogY * q11EdgeS000G013082F03LogY) = N3.frac (9811930350742487951281) (5281164534598211017369521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082F03LogY ^ 2) = (q11EdgeS000G013082F03LogY * q11EdgeS000G013082F03LogY) := pow_two q11EdgeS000G013082F03LogY
  have hBridge10 : (q11EdgeS000G013082F03LogY ^ 2) = N3.frac (9811930350742487951281) (5281164534598211017369521) := hBridge9.trans hBridge8
  have hInt11 : (147295369566878325016037537434109386792706421033743487470682207923760607761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5281164534598211017369521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (777891081867134464050444288490538657523014514270178534309693793635551786133210600161441846477452481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (944633558952115308309217717603168585299451085886619369516361921041 : Int) * (9811930350742487951281 : Int) * (777891081867134464050444288490538657523014514270178534309693793635551786133210600161441846477452481 : Int) = (9268678687412153426196456340556047837457211400604425781309283143769746960912253576803521 : Int) * 147295369566878325016037537434109386792706421033743487470682207923760607761 * 5281164534598211017369521 := rfl
  have hBridge15 : (q11EdgeS000G013082F03LogP3 * (q11EdgeS000G013082F03LogY ^ 2)) = N3.frac (9268678687412153426196456340556047837457211400604425781309283143769746960912253576803521) (777891081867134464050444288490538657523014514270178534309693793635551786133210600161441846477452481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (777891081867134464050444288490538657523014514270178534309693793635551786133210600161441846477452481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (777891081867134464050444288490538657523014514270178534309693793635551786133210600161441846477452481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9268678687412153426196456340556047837457211400604425781309283143769746960912253576803521 : Int) * 777891081867134464050444288490538657523014514270178534309693793635551786133210600161441846477452481 = (9268678687412153426196456340556047837457211400604425781309283143769746960912253576803521 : Int) * 777891081867134464050444288490538657523014514270178534309693793635551786133210600161441846477452481 := rfl
  have hBridge19 : (q11EdgeS000G013082F03LogP3 * (q11EdgeS000G013082F03LogY ^ 2)) = q11EdgeS000G013082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082F03LogY ^ 2) 3 q11EdgeS000G013082F03LogP3 q11EdgeS000G013082F03LogP4 q11EdgeS000G013082F03LogP3_exact hBridge19
theorem q11EdgeS000G013082F03LogP5_exact : (q11EdgeS000G013082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G013082F03LogP5 := by
  have hBridge1 : q11EdgeS000G013082F03LogP5 = N3.frac (90943629724299353411052013031428873356919901759144409053285114678563541000839550957330038831811960691957260401) (4108170793336944047238720220397088764076667290652873317998343395456592973873028742782378496081681478677399722780377895231601) := rfl
  have hBridge2 : q11EdgeS000G013082F03LogP4 = N3.frac (9268678687412153426196456340556047837457211400604425781309283143769746960912253576803521) (777891081867134464050444288490538657523014514270178534309693793635551786133210600161441846477452481) := rfl
  have hBridge3 : q11EdgeS000G013082F03LogY = N3.frac (99055188409) (2298078443961) := rfl
  have hInt4 : (2298078443961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2298078443961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5281164534598211017369521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (99055188409 : Int) * (99055188409 : Int) * (5281164534598211017369521 : Int) = (9811930350742487951281 : Int) * 2298078443961 * 2298078443961 := rfl
  have hBridge8 : (q11EdgeS000G013082F03LogY * q11EdgeS000G013082F03LogY) = N3.frac (9811930350742487951281) (5281164534598211017369521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082F03LogY ^ 2) = (q11EdgeS000G013082F03LogY * q11EdgeS000G013082F03LogY) := pow_two q11EdgeS000G013082F03LogY
  have hBridge10 : (q11EdgeS000G013082F03LogY ^ 2) = N3.frac (9811930350742487951281) (5281164534598211017369521) := hBridge9.trans hBridge8
  have hInt11 : (777891081867134464050444288490538657523014514270178534309693793635551786133210600161441846477452481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5281164534598211017369521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4108170793336944047238720220397088764076667290652873317998343395456592973873028742782378496081681478677399722780377895231601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9268678687412153426196456340556047837457211400604425781309283143769746960912253576803521 : Int) * (9811930350742487951281 : Int) * (4108170793336944047238720220397088764076667290652873317998343395456592973873028742782378496081681478677399722780377895231601 : Int) = (90943629724299353411052013031428873356919901759144409053285114678563541000839550957330038831811960691957260401 : Int) * 777891081867134464050444288490538657523014514270178534309693793635551786133210600161441846477452481 * 5281164534598211017369521 := rfl
  have hBridge15 : (q11EdgeS000G013082F03LogP4 * (q11EdgeS000G013082F03LogY ^ 2)) = N3.frac (90943629724299353411052013031428873356919901759144409053285114678563541000839550957330038831811960691957260401) (4108170793336944047238720220397088764076667290652873317998343395456592973873028742782378496081681478677399722780377895231601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4108170793336944047238720220397088764076667290652873317998343395456592973873028742782378496081681478677399722780377895231601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4108170793336944047238720220397088764076667290652873317998343395456592973873028742782378496081681478677399722780377895231601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (90943629724299353411052013031428873356919901759144409053285114678563541000839550957330038831811960691957260401 : Int) * 4108170793336944047238720220397088764076667290652873317998343395456592973873028742782378496081681478677399722780377895231601 = (90943629724299353411052013031428873356919901759144409053285114678563541000839550957330038831811960691957260401 : Int) * 4108170793336944047238720220397088764076667290652873317998343395456592973873028742782378496081681478677399722780377895231601 := rfl
  have hBridge19 : (q11EdgeS000G013082F03LogP4 * (q11EdgeS000G013082F03LogY ^ 2)) = q11EdgeS000G013082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082F03LogY ^ 2) 4 q11EdgeS000G013082F03LogP4 q11EdgeS000G013082F03LogP5 q11EdgeS000G013082F03LogP4_exact hBridge19
theorem q11EdgeS000G013082F03LogP6_exact : (q11EdgeS000G013082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G013082F03LogP6 := by
  have hBridge1 : q11EdgeS000G013082F03LogP6 = N3.frac (892332560698539507535330153868997454575705305032416880164305904103227195910066749924292365471838305388414681454628119759151918523681) (21695925895843265444029395361405200343793494300272753115310219126279789358343215527633060439059447696157401119969433736177018268551277504972093433121) := rfl
  have hBridge2 : q11EdgeS000G013082F03LogP5 = N3.frac (90943629724299353411052013031428873356919901759144409053285114678563541000839550957330038831811960691957260401) (4108170793336944047238720220397088764076667290652873317998343395456592973873028742782378496081681478677399722780377895231601) := rfl
  have hBridge3 : q11EdgeS000G013082F03LogY = N3.frac (99055188409) (2298078443961) := rfl
  have hInt4 : (2298078443961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2298078443961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5281164534598211017369521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (99055188409 : Int) * (99055188409 : Int) * (5281164534598211017369521 : Int) = (9811930350742487951281 : Int) * 2298078443961 * 2298078443961 := rfl
  have hBridge8 : (q11EdgeS000G013082F03LogY * q11EdgeS000G013082F03LogY) = N3.frac (9811930350742487951281) (5281164534598211017369521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082F03LogY ^ 2) = (q11EdgeS000G013082F03LogY * q11EdgeS000G013082F03LogY) := pow_two q11EdgeS000G013082F03LogY
  have hBridge10 : (q11EdgeS000G013082F03LogY ^ 2) = N3.frac (9811930350742487951281) (5281164534598211017369521) := hBridge9.trans hBridge8
  have hInt11 : (4108170793336944047238720220397088764076667290652873317998343395456592973873028742782378496081681478677399722780377895231601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5281164534598211017369521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21695925895843265444029395361405200343793494300272753115310219126279789358343215527633060439059447696157401119969433736177018268551277504972093433121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (90943629724299353411052013031428873356919901759144409053285114678563541000839550957330038831811960691957260401 : Int) * (9811930350742487951281 : Int) * (21695925895843265444029395361405200343793494300272753115310219126279789358343215527633060439059447696157401119969433736177018268551277504972093433121 : Int) = (892332560698539507535330153868997454575705305032416880164305904103227195910066749924292365471838305388414681454628119759151918523681 : Int) * 4108170793336944047238720220397088764076667290652873317998343395456592973873028742782378496081681478677399722780377895231601 * 5281164534598211017369521 := rfl
  have hBridge15 : (q11EdgeS000G013082F03LogP5 * (q11EdgeS000G013082F03LogY ^ 2)) = N3.frac (892332560698539507535330153868997454575705305032416880164305904103227195910066749924292365471838305388414681454628119759151918523681) (21695925895843265444029395361405200343793494300272753115310219126279789358343215527633060439059447696157401119969433736177018268551277504972093433121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21695925895843265444029395361405200343793494300272753115310219126279789358343215527633060439059447696157401119969433736177018268551277504972093433121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21695925895843265444029395361405200343793494300272753115310219126279789358343215527633060439059447696157401119969433736177018268551277504972093433121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (892332560698539507535330153868997454575705305032416880164305904103227195910066749924292365471838305388414681454628119759151918523681 : Int) * 21695925895843265444029395361405200343793494300272753115310219126279789358343215527633060439059447696157401119969433736177018268551277504972093433121 = (892332560698539507535330153868997454575705305032416880164305904103227195910066749924292365471838305388414681454628119759151918523681 : Int) * 21695925895843265444029395361405200343793494300272753115310219126279789358343215527633060439059447696157401119969433736177018268551277504972093433121 := rfl
  have hBridge19 : (q11EdgeS000G013082F03LogP5 * (q11EdgeS000G013082F03LogY ^ 2)) = q11EdgeS000G013082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082F03LogY ^ 2) 5 q11EdgeS000G013082F03LogP5 q11EdgeS000G013082F03LogP6 q11EdgeS000G013082F03LogP5_exact hBridge19
def q11EdgeS000G013082F03LogPositive : QI := ⟨((3905461255119 : Rat) / 1099511627776), ((3905461255121 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G013082F03LogPositive_exact : logPos q11EdgeS000G013082F03LogArgument q11EdgeS000G013082F03LogK = q11EdgeS000G013082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G013082F03LogArgument q11EdgeS000G013082F03LogK q11EdgeS000G013082F03LogDown q11EdgeS000G013082F03LogUp q11EdgeS000G013082F03LogY q11EdgeS000G013082F03LogH0 q11EdgeS000G013082F03LogP6 q11EdgeS000G013082F03LogPositive
    q11EdgeS000G013082F03LogDown_exact q11EdgeS000G013082F03LogUp_exact q11EdgeS000G013082F03LogY_exact q11EdgeS000G013082F03LogH0_exact q11EdgeS000G013082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G013082F03LogDown = N3.frac (1198566816185) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G013082F03LogUp = N3.frac (599283408093) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G013082F03LogY = N3.frac (99055188409) (2298078443961) := rfl
  have hBridge7 : q11EdgeS000G013082F03LogH0 = N3.frac (1582626367483815739486164386305107198584373976655594022390323984866527193436218485079113741717525560479306640940225787895973452) (1581645755434723458186907284852879174169516906901356227429362207250788294941116065971215720991447369290798893270445489664166385) := rfl
  have hBridge8 : q11EdgeS000G013082F03LogP6 = N3.frac (892332560698539507535330153868997454575705305032416880164305904103227195910066749924292365471838305388414681454628119759151918523681) (21695925895843265444029395361405200343793494300272753115310219126279789358343215527633060439059447696157401119969433736177018268551277504972093433121) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1198566816185 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1198566816184 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G013082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2298078443961 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2298078443960 rfl
  have hInt15 : (0 : Int) * 2298078443961 ≤ (99055188409 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 99055188409 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G013082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2298078443961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1581645755434723458186907284852879174169516906901356227429362207250788294941116065971215720991447369290798893270445489664166385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3634746016546949643898512739477679957386226117850950421251425928281551956528912337007829246311486094609026056761526285236698194501002450985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (99055188409 : Int) * (1582626367483815739486164386305107198584373976655594022390323984866527193436218485079113741717525560479306640940225787895973452 : Int) * (3634746016546949643898512739477679957386226117850950421251425928281551956528912337007829246311486094609026056761526285236698194501002450985 : Int) = (156767353012160639333041674134198252914717342340936433591687706859505515863346610164000166956570457650551043664018978327036121980322117868 : Int) * 2298078443961 * 1581645755434723458186907284852879174169516906901356227429362207250788294941116065971215720991447369290798893270445489664166385 := rfl
  have hBridge21 : (q11EdgeS000G013082F03LogY * q11EdgeS000G013082F03LogH0) = N3.frac (156767353012160639333041674134198252914717342340936433591687706859505515863346610164000166956570457650551043664018978327036121980322117868) (3634746016546949643898512739477679957386226117850950421251425928281551956528912337007829246311486094609026056761526285236698194501002450985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (3634746016546949643898512739477679957386226117850950421251425928281551956528912337007829246311486094609026056761526285236698194501002450985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3634746016546949643898512739477679957386226117850950421251425928281551956528912337007829246311486094609026056761526285236698194501002450985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (156767353012160639333041674134198252914717342340936433591687706859505515863346610164000166956570457650551043664018978327036121980322117868 : Int) * (3634746016546949643898512739477679957386226117850950421251425928281551956528912337007829246311486094609026056761526285236698194501002450985 : Int) = (313534706024321278666083348268396505829434684681872867183375413719011031726693220328000333913140915301102087328037956654072243960644235736 : Int) * 1 * 3634746016546949643898512739477679957386226117850950421251425928281551956528912337007829246311486094609026056761526285236698194501002450985 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G013082F03LogY * q11EdgeS000G013082F03LogH0)) = N3.frac (313534706024321278666083348268396505829434684681872867183375413719011031726693220328000333913140915301102087328037956654072243960644235736) (3634746016546949643898512739477679957386226117850950421251425928281551956528912337007829246311486094609026056761526285236698194501002450985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2298078443961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (21695925895843265444029395361405200343793494300272753115310219126279789358343215527633060439059447696157401119969433736177018268551277504972093433121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (49858939623012656409556154630081734040478415625485730977117623575522999291344223372724237131174003027961466684713074964315980735440990230364970917515414099832281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (99055188409 : Int) * (892332560698539507535330153868997454575705305032416880164305904103227195910066749924292365471838305388414681454628119759151918523681 : Int) * (49858939623012656409556154630081734040478415625485730977117623575522999291344223372724237131174003027961466684713074964315980735440990230364970917515414099832281 : Int) = (88390169923479259570042203615512503166937908144046869917307296207656256075804416133517066747813229523832696197309906587772208991417038583213529 : Int) * 2298078443961 * 21695925895843265444029395361405200343793494300272753115310219126279789358343215527633060439059447696157401119969433736177018268551277504972093433121 := rfl
  have hBridge31 : (q11EdgeS000G013082F03LogY * q11EdgeS000G013082F03LogP6) = N3.frac (88390169923479259570042203615512503166937908144046869917307296207656256075804416133517066747813229523832696197309906587772208991417038583213529) (49858939623012656409556154630081734040478415625485730977117623575522999291344223372724237131174003027961466684713074964315980735440990230364970917515414099832281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2298078443961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2298078443961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5281164534598211017369521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (99055188409 : Int) * (99055188409 : Int) * (5281164534598211017369521 : Int) = (9811930350742487951281 : Int) * 2298078443961 * 2298078443961 := rfl
  have hBridge36 : (q11EdgeS000G013082F03LogY * q11EdgeS000G013082F03LogY) = N3.frac (9811930350742487951281) (5281164534598211017369521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G013082F03LogY ^ 2) = (q11EdgeS000G013082F03LogY * q11EdgeS000G013082F03LogY) := pow_two q11EdgeS000G013082F03LogY
  have hBridge38 : (q11EdgeS000G013082F03LogY ^ 2) = N3.frac (9811930350742487951281) (5281164534598211017369521) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5281164534598211017369521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5281164534598211017369521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5281164534598211017369521 - (9811930350742487951281 : Int) * 1) * (5281164534598211017369521 : Int) = (5271352604247468529418240 : Int) * 1 * 5281164534598211017369521 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G013082F03LogY ^ 2)) = N3.frac (5271352604247468529418240) (5281164534598211017369521) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (49858939623012656409556154630081734040478415625485730977117623575522999291344223372724237131174003027961466684713074964315980735440990230364970917515414099832281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5281164534598211017369521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (49766306182085390506870070916223576195420539573020039778082523530620982776671346466851180359063225145000302622929584008560104559811061358851110995788965756272640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5271352604247468529418240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (88390169923479259570042203615512503166937908144046869917307296207656256075804416133517066747813229523832696197309906587772208991417038583213529 : Int) * 5281164534598211017369521 * (49766306182085390506870070916223576195420539573020039778082523530620982776671346466851180359063225145000302622929584008560104559811061358851110995788965756272640 : Int) = (88390169923479259570042203615512503166937908144046869917307296207656256075804416133517066747813229523832696197309906587772208991417038583213529 : Int) * 49858939623012656409556154630081734040478415625485730977117623575522999291344223372724237131174003027961466684713074964315980735440990230364970917515414099832281 * (5271352604247468529418240 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G013082F03LogY * q11EdgeS000G013082F03LogP6) / ((1 : Rat) - (q11EdgeS000G013082F03LogY ^ 2))) = N3.frac (88390169923479259570042203615512503166937908144046869917307296207656256075804416133517066747813229523832696197309906587772208991417038583213529) (49766306182085390506870070916223576195420539573020039778082523530620982776671346466851180359063225145000302622929584008560104559811061358851110995788965756272640) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (49766306182085390506870070916223576195420539573020039778082523530620982776671346466851180359063225145000302622929584008560104559811061358851110995788965756272640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (24883153091042695253435035458111788097710269786510019889041261765310491388335673233425590179531612572500151311464792004280052279905530679425555497894482878136320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (88390169923479259570042203615512503166937908144046869917307296207656256075804416133517066747813229523832696197309906587772208991417038583213529 : Int) * (24883153091042695253435035458111788097710269786510019889041261765310491388335673233425590179531612572500151311464792004280052279905530679425555497894482878136320 : Int) = (88390169923479259570042203615512503166937908144046869917307296207656256075804416133517066747813229523832696197309906587772208991417038583213529 : Int) * 1 * 49766306182085390506870070916223576195420539573020039778082523530620982776671346466851180359063225145000302622929584008560104559811061358851110995788965756272640 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G013082F03LogY * q11EdgeS000G013082F03LogP6) / ((1 : Rat) - (q11EdgeS000G013082F03LogY ^ 2)))) = N3.frac (88390169923479259570042203615512503166937908144046869917307296207656256075804416133517066747813229523832696197309906587772208991417038583213529) (24883153091042695253435035458111788097710269786510019889041261765310491388335673233425590179531612572500151311464792004280052279905530679425555497894482878136320) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS000G013082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS000G013082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G013082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G013082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((599283408093 : Int) * 1099511627776 - (1198566816185 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS000G013082F03LogUp - q11EdgeS000G013082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1198566816185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1198566816185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1198566816185 : Int) = (1 : Int) * 1099511627776 * (1198566816185 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G013082F03LogUp - q11EdgeS000G013082F03LogDown) / q11EdgeS000G013082F03LogDown) = N3.frac (1) (1198566816185) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (3634746016546949643898512739477679957386226117850950421251425928281551956528912337007829246311486094609026056761526285236698194501002450985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (24883153091042695253435035458111788097710269786510019889041261765310491388335673233425590179531612572500151311464792004280052279905530679425555497894482878136320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (638667596003429178171499243424869227841230257853757177152059051976302612300615612991256814607978056027503883660929661443188008517575287438589257779291727205498880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((313534706024321278666083348268396505829434684681872867183375413719011031726693220328000333913140915301102087328037956654072243960644235736 : Int) * 24883153091042695253435035458111788097710269786510019889041261765310491388335673233425590179531612572500151311464792004280052279905530679425555497894482878136320 - (88390169923479259570042203615512503166937908144046869917307296207656256075804416133517066747813229523832696197309906587772208991417038583213529 : Int) * 3634746016546949643898512739477679957386226117850950421251425928281551956528912337007829246311486094609026056761526285236698194501002450985) * (638667596003429178171499243424869227841230257853757177152059051976302612300615612991256814607978056027503883660929661443188008517575287438589257779291727205498880 : Int) = (55091732970775678806335208126637593431755746702240209746658251187647502830973261859328313036490658783274773067513697790451293635695493601454049045896576280793577 : Int) * 3634746016546949643898512739477679957386226117850950421251425928281551956528912337007829246311486094609026056761526285236698194501002450985 * 24883153091042695253435035458111788097710269786510019889041261765310491388335673233425590179531612572500151311464792004280052279905530679425555497894482878136320 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G013082F03LogY * q11EdgeS000G013082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G013082F03LogY * q11EdgeS000G013082F03LogP6) / ((1 : Rat) - (q11EdgeS000G013082F03LogY ^ 2))))) = N3.frac (55091732970775678806335208126637593431755746702240209746658251187647502830973261859328313036490658783274773067513697790451293635695493601454049045896576280793577) (638667596003429178171499243424869227841230257853757177152059051976302612300615612991256814607978056027503883660929661443188008517575287438589257779291727205498880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G013082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (638667596003429178171499243424869227841230257853757177152059051976302612300615612991256814607978056027503883660929661443188008517575287438589257779291727205498880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (12181617660587867320470795505998024517845730931353705924073391952062656637203514346909652988586007233190610573977082470763931436873918293735299258790812057600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((55091732970775678806335208126637593431755746702240209746658251187647502830973261859328313036490658783274773067513697790451293635695493601454049045896576280793577 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 638667596003429178171499243424869227841230257853757177152059051976302612300615612991256814607978056027503883660929661443188008517575287438589257779291727205498880) * (12181617660587867320470795505998024517845730931353705924073391952062656637203514346909652988586007233190610573977082470763931436873918293735299258790812057600000000000000000000 : Int) = (43269061096089388427668667062921078871116370475651953638163239498593451674130070531560925287682661892449889388197997528503340438040862449866876871545983667295210366282446585221 : Int) * 638667596003429178171499243424869227841230257853757177152059051976302612300615612991256814607978056027503883660929661443188008517575287438589257779291727205498880 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G013082F03LogY * q11EdgeS000G013082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G013082F03LogY * q11EdgeS000G013082F03LogP6) / ((1 : Rat) - (q11EdgeS000G013082F03LogY ^ 2))))) + ((q11EdgeS000G013082F03LogK : Rat) * L2.lo)) = N3.frac (43269061096089388427668667062921078871116370475651953638163239498593451674130070531560925287682661892449889388197997528503340438040862449866876871545983667295210366282446585221) (12181617660587867320470795505998024517845730931353705924073391952062656637203514346909652988586007233190610573977082470763931436873918293735299258790812057600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (3634746016546949643898512739477679957386226117850950421251425928281551956528912337007829246311486094609026056761526285236698194501002450985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (24883153091042695253435035458111788097710269786510019889041261765310491388335673233425590179531612572500151311464792004280052279905530679425555497894482878136320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1916002788010287534514497730274607683523690773561271531456177155928907836901846838973770443823934168082511650982788984329564025552725862315767773337875181616496640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((313534706024321278666083348268396505829434684681872867183375413719011031726693220328000333913140915301102087328037956654072243960644235736 : Int) * 24883153091042695253435035458111788097710269786510019889041261765310491388335673233425590179531612572500151311464792004280052279905530679425555497894482878136320 + (88390169923479259570042203615512503166937908144046869917307296207656256075804416133517066747813229523832696197309906587772208991417038583213529 : Int) * 3634746016546949643898512739477679957386226117850950421251425928281551956528912337007829246311486094609026056761526285236698194501002450985) * (1916002788010287534514497730274607683523690773561271531456177155928907836901846838973770443823934168082511650982788984329564025552725862315767773337875181616496640 : Int) = (165275198912327050031091792595718754081766596895646116948412607746160475758243401557048374783352060911452598365778440041589095292812095321282331815913670657264197 : Int) * 3634746016546949643898512739477679957386226117850950421251425928281551956528912337007829246311486094609026056761526285236698194501002450985 * 24883153091042695253435035458111788097710269786510019889041261765310491388335673233425590179531612572500151311464792004280052279905530679425555497894482878136320 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G013082F03LogY * q11EdgeS000G013082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G013082F03LogY * q11EdgeS000G013082F03LogP6) / ((1 : Rat) - (q11EdgeS000G013082F03LogY ^ 2))))) = N3.frac (165275198912327050031091792595718754081766596895646116948412607746160475758243401557048374783352060911452598365778440041589095292812095321282331815913670657264197) (1916002788010287534514497730274607683523690773561271531456177155928907836901846838973770443823934168082511650982788984329564025552725862315767773337875181616496640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1916002788010287534514497730274607683523690773561271531456177155928907836901846838973770443823934168082511650982788984329564025552725862315767773337875181616496640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1198566816185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1916002788010287534514497730274607683523690773561271531456177155928907836901846838973770443823934168082511650982788984329564025552725862315767773337875181616496640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((165275198912327050031091792595718754081766596895646116948412607746160475758243401557048374783352060911452598365778440041589095292812095321282331815913670657264197 : Int) * 1198566816185 + (1 : Int) * 1916002788010287534514497730274607683523690773561271531456177155928907836901846838973770443823934168082511650982788984329564025552725862315767773337875181616496640) * (1916002788010287534514497730274607683523690773561271531456177155928907836901846838973770443823934168082511650982788984329564025552725862315767773337875181616496640 : Int) = (165275198913925628234774139969194896997258027658032396865676569229608007048389777967510223581140175559399878893702103792777841027584420324997306798692183859087941 : Int) * 1916002788010287534514497730274607683523690773561271531456177155928907836901846838973770443823934168082511650982788984329564025552725862315767773337875181616496640 * 1198566816185 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G013082F03LogY * q11EdgeS000G013082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G013082F03LogY * q11EdgeS000G013082F03LogP6) / ((1 : Rat) - (q11EdgeS000G013082F03LogY ^ 2))))) + ((q11EdgeS000G013082F03LogUp - q11EdgeS000G013082F03LogDown) / q11EdgeS000G013082F03LogDown)) = N3.frac (165275198913925628234774139969194896997258027658032396865676569229608007048389777967510223581140175559399878893702103792777841027584420324997306798692183859087941) (1916002788010287534514497730274607683523690773561271531456177155928907836901846838973770443823934168082511650982788984329564025552725862315767773337875181616496640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G013082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1916002788010287534514497730274607683523690773561271531456177155928907836901846838973770443823934168082511650982788984329564025552725862315767773337875181616496640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (36544852981763601961412386517994073553537192794061117772220175856187969911610543040728958965758021699571831721931247412291794310621754881205897776372436172800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((165275198913925628234774139969194896997258027658032396865676569229608007048389777967510223581140175559399878893702103792777841027584420324997306798692183859087941 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 1916002788010287534514497730274607683523690773561271531456177155928907836901846838973770443823934168082511650982788984329564025552725862315767773337875181616496640) * (36544852981763601961412386517994073553537192794061117772220175856187969911610543040728958965758021699571831721931247412291794310621754881205897776372436172800000000000000000000 : Int) = (129807183288298656002331038754554053003855155360875477728975655033226793930256706310739024025435403154088491328776287073688971020684856263676157420301366611784885876120315217777 : Int) * 1916002788010287534514497730274607683523690773561271531456177155928907836901846838973770443823934168082511650982788984329564025552725862315767773337875181616496640 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G013082F03LogY * q11EdgeS000G013082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G013082F03LogY * q11EdgeS000G013082F03LogP6) / ((1 : Rat) - (q11EdgeS000G013082F03LogY ^ 2))))) + ((q11EdgeS000G013082F03LogUp - q11EdgeS000G013082F03LogDown) / q11EdgeS000G013082F03LogDown)) + ((q11EdgeS000G013082F03LogK : Rat) * L2.hi)) = N3.frac (129807183288298656002331038754554053003855155360875477728975655033226793930256706310739024025435403154088491328776287073688971020684856263676157420301366611784885876120315217777) (36544852981763601961412386517994073553537192794061117772220175856187969911610543040728958965758021699571831721931247412291794310621754881205897776372436172800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (12181617660587867320470795505998024517845730931353705924073391952062656637203514346909652988586007233190610573977082470763931436873918293735299258790812057600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3905461255119 : Int) * 12181617660587867320470795505998024517845730931353705924073391952062656637203514346909652988586007233190610573977082470763931436873918293735299258790812057600000000000000000000 ≤ (43269061096089388427668667062921078871116370475651953638163239498593451674130070531560925287682661892449889388197997528503340438040862449866876871545983667295210366282446585221 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1169373316996940305122916802917874824541751567653725729567641414773187386745605476827470282808038518239520136855509875319487449128225546655706923131842105162030692114414698496 rfl
  have hInt114 : (43269061096089388427668667062921078871116370475651953638163239498593451674130070531560925287682661892449889388197997528503340438040862449866876871545983667295210366282446585221 : Int) * 1099511627776 < ((3905461255119 : Int)+1) * 12181617660587867320470795505998024517845730931353705924073391952062656637203514346909652988586007233190610573977082470763931436873918293735299258790812057600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11012244343590927015347878703080149693303979363699980194505750537289469250457908870082182705777968714951090437121572595444443987745692747079592335658969952437969307885585301503 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G013082F03LogY * q11EdgeS000G013082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G013082F03LogY * q11EdgeS000G013082F03LogP6) / ((1 : Rat) - (q11EdgeS000G013082F03LogY ^ 2))))) + ((q11EdgeS000G013082F03LogK : Rat) * L2.lo))) = N3.frac (3905461255119) 1099511627776 := root129_rdn_cert (3905461255119 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (36544852981763601961412386517994073553537192794061117772220175856187969911610543040728958965758021699571831721931247412291794310621754881205897776372436172800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3905461255121 : Int)-1) * 36544852981763601961412386517994073553537192794061117772220175856187969911610543040728958965758021699571831721931247412291794310621754881205897776372436172800000000000000000000 < (129807183288298656002331038754554053003855155360875477728975655033226793930256706310739024025435403154088491328776287073688971020684856263676157420301366611784885876120315217777 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 488167406360412948965586128000789070216525542511958364049970390960888790934613591751620072640167119836241384865064053984510855789278058464935805360529671439672720213202173951 rfl
  have hInt118 : (129807183288298656002331038754554053003855155360875477728975655033226793930256706310739024025435403154088491328776287073688971020684856263676157420301366611784885876120315217777 : Int) * 1099511627776 ≤ (3905461255121 : Int) * 36544852981763601961412386517994073553537192794061117772220175856187969911610543040728958965758021699571831721931247412291794310621754881205897776372436172800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36056685575403189012446800389993284483320667251549159408170205465227081120675929448977338893117854579735590337066183358307283454832476822740961971011906501360327279786797826048 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G013082F03LogY * q11EdgeS000G013082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G013082F03LogY * q11EdgeS000G013082F03LogP6) / ((1 : Rat) - (q11EdgeS000G013082F03LogY ^ 2))))) + ((q11EdgeS000G013082F03LogUp - q11EdgeS000G013082F03LogDown) / q11EdgeS000G013082F03LogDown)) + ((q11EdgeS000G013082F03LogK : Rat) * L2.hi))) = N3.frac (3905461255121) 1099511627776 := root129_rup_cert (3905461255121 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G013082F03LogPositive.lo = N3.frac (3905461255119) (1099511627776) := rfl
  have hBridge121 : q11EdgeS000G013082F03LogPositive.hi = N3.frac (3905461255121) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3905461255119 : Int) * 1099511627776 = (3905461255119 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G013082F03LogY * q11EdgeS000G013082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G013082F03LogY * q11EdgeS000G013082F03LogP6) / ((1 : Rat) - (q11EdgeS000G013082F03LogY ^ 2))))) + ((q11EdgeS000G013082F03LogK : Rat) * L2.lo))) = q11EdgeS000G013082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3905461255121 : Int) * 1099511627776 = (3905461255121 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G013082F03LogY * q11EdgeS000G013082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G013082F03LogY * q11EdgeS000G013082F03LogP6) / ((1 : Rat) - (q11EdgeS000G013082F03LogY ^ 2))))) + ((q11EdgeS000G013082F03LogUp - q11EdgeS000G013082F03LogDown) / q11EdgeS000G013082F03LogDown)) + ((q11EdgeS000G013082F03LogK : Rat) * L2.hi))) = q11EdgeS000G013082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G013082F03LogValue : QI := ⟨((3905461255119 : Rat) / 1099511627776), ((3905461255121 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G013082F03LogValue_exact : logI q11EdgeS000G013082F03LogArgument = q11EdgeS000G013082F03LogValue := by
  refine q11LogI082_exact q11EdgeS000G013082F03LogArgument q11EdgeS000G013082F03LogK q11EdgeS000G013082F03LogPositive q11EdgeS000G013082F03LogValue q11EdgeS000G013082F03LogK_exact q11EdgeS000G013082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G013082F03LogArgument = N3.frac (5451619709529010161442891691607832935561) (156283508246437647231616054164025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (156283508246437647231616054164025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 156283508246437647231616054164024999999 rfl
  have hInt7 : (0 : Int) * 156283508246437647231616054164025000000 < (5451619709529010161442891691607832935561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5451619709529010161442891691607832935560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G013082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G013082F03LogPositive.lo = N3.frac (3905461255119) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G013082F03LogPositive.hi = N3.frac (3905461255121) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G013082F03LogValue.lo = N3.frac (3905461255119) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G013082F03LogValue.hi = N3.frac (3905461255121) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3905461255119 : Int) * 1099511627776 = (3905461255119 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G013082F03LogPositive.lo = q11EdgeS000G013082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3905461255121 : Int) * 1099511627776 = (3905461255121 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G013082F03LogPositive.hi = q11EdgeS000G013082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G013082F03AtanMagnitude : Rat := ((24611496532089326527 : Rat) / 98801477500000000)
def q11EdgeS000G013082F03AtanReduced : Rat := ((98801477500000000 : Rat) / 24611496532089326527)
def q11EdgeS000G013082F03AtanRatio : Rat := ((98801477500000000 : Rat) / 24611496532089326527)
def q11EdgeS000G013082F03AtanDown : Rat := ((4413927987 : Rat) / 1099511627776)
def q11EdgeS000G013082F03AtanUp : Rat := ((1103481997 : Rat) / 274877906944)
def q11EdgeS000G013082F03AtanIndex : Nat := 0
theorem q11EdgeS000G013082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G013082F03AtanArgument = q11EdgeS000G013082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS000G013082F03AtanArgument = N3.frac (24611496532089326527) (98801477500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (98801477500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98801477499999999 rfl
  have hInt5 : (0 : Int) * 98801477500000000 ≤ (24611496532089326527 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24611496532089326527 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G013082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G013082F03AtanMagnitude = N3.frac (24611496532089326527) (98801477500000000) := rfl
  have hInt8 : (98801477500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (98801477500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24611496532089326527 : Int) * 98801477500000000 = (24611496532089326527 : Int) * 98801477500000000 := rfl
  have hBridge11 : q11EdgeS000G013082F03AtanArgument = q11EdgeS000G013082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G013082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS000G013082F03AtanMagnitude = q11EdgeS000G013082F03AtanReduced := by
  have hBridge1 : q11EdgeS000G013082F03AtanMagnitude = N3.frac (24611496532089326527) (98801477500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (98801477500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98801477499999999 rfl
  have hInt5 : (1 : Int) * 98801477500000000 < (24611496532089326527 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24512695054589326526 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G013082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (98801477500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24611496532089326527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24611496532089326527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 98801477500000000 * (24611496532089326527 : Int) = (98801477500000000 : Int) * 1 * (24611496532089326527 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G013082F03AtanMagnitude) = N3.frac (98801477500000000) (24611496532089326527) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G013082F03AtanReduced = N3.frac (98801477500000000) (24611496532089326527) := rfl
  have hInt14 : (24611496532089326527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (24611496532089326527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (98801477500000000 : Int) * 24611496532089326527 = (98801477500000000 : Int) * 24611496532089326527 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G013082F03AtanMagnitude) = q11EdgeS000G013082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G013082F03AtanIndex_exact : atIdx q11EdgeS000G013082F03AtanReduced = q11EdgeS000G013082F03AtanIndex := by
  have hBridge1 : q11EdgeS000G013082F03AtanReduced = N3.frac (98801477500000000) (24611496532089326527) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (24611496532089326527 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24611496532089326526 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (98801477500000000 : Int) * 8 < (1 : Int) * 24611496532089326527 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23821084712089326526 rfl
  have hBridge13 : q11EdgeS000G013082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G013082F03AtanIndex]
theorem q11EdgeS000G013082F03AtanRatio_exact : (q11EdgeS000G013082F03AtanReduced - (q11EdgeS000G013082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS000G013082F03AtanReduced * ((q11EdgeS000G013082F03AtanIndex : Rat) / 4)) = q11EdgeS000G013082F03AtanRatio := by
  have hBridge1 : q11EdgeS000G013082F03AtanReduced = N3.frac (98801477500000000) (24611496532089326527) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G013082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G013082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G013082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G013082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (24611496532089326527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24611496532089326527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((98801477500000000 : Int) * 1 - (0 : Int) * 24611496532089326527) * (24611496532089326527 : Int) = (98801477500000000 : Int) * 24611496532089326527 * 1 := rfl
  have hBridge16 : (q11EdgeS000G013082F03AtanReduced - ((q11EdgeS000G013082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (98801477500000000) (24611496532089326527) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (24611496532089326527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (98801477500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 24611496532089326527 * 1 := rfl
  have hBridge22 : (q11EdgeS000G013082F03AtanReduced * ((q11EdgeS000G013082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G013082F03AtanReduced * ((q11EdgeS000G013082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (24611496532089326527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24611496532089326527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (98801477500000000 : Int) * 1 * (24611496532089326527 : Int) = (98801477500000000 : Int) * 24611496532089326527 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G013082F03AtanReduced - ((q11EdgeS000G013082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G013082F03AtanReduced * ((q11EdgeS000G013082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (98801477500000000) (24611496532089326527) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G013082F03AtanRatio = N3.frac (98801477500000000) (24611496532089326527) := rfl
  have hInt35 : (24611496532089326527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (24611496532089326527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (98801477500000000 : Int) * 24611496532089326527 = (98801477500000000 : Int) * 24611496532089326527 := rfl
  have hBridge38 : ((q11EdgeS000G013082F03AtanReduced - ((q11EdgeS000G013082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G013082F03AtanReduced * ((q11EdgeS000G013082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G013082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G013082F03AtanDown_exact : rdn q11EdgeS000G013082F03AtanRatio = q11EdgeS000G013082F03AtanDown := by
  have hBridge1 : q11EdgeS000G013082F03AtanRatio = N3.frac (98801477500000000) (24611496532089326527) := rfl
  have hInt2 : 0 < (24611496532089326527 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (4413927987 : Int) * 24611496532089326527 ≤ (98801477500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7756317098493188851 rfl
  have hInt4 : (98801477500000000 : Int) * 1099511627776 < ((4413927987 : Int)+1) * 24611496532089326527 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16855179433596137675 rfl
  have hBridge5 : (rdn q11EdgeS000G013082F03AtanRatio) = N3.frac (4413927987) 1099511627776 := root129_rdn_cert (4413927987 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G013082F03AtanDown = N3.frac (4413927987) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4413927987 : Int) * 1099511627776 = (4413927987 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G013082F03AtanRatio) = q11EdgeS000G013082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G013082F03AtanUp_exact : rup q11EdgeS000G013082F03AtanRatio = q11EdgeS000G013082F03AtanUp := by
  have hBridge1 : q11EdgeS000G013082F03AtanRatio = N3.frac (98801477500000000) (24611496532089326527) := rfl
  have hInt2 : 0 < (24611496532089326527 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((4413927988 : Int)-1) * 24611496532089326527 < (98801477500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7756317098493188850 rfl
  have hInt4 : (98801477500000000 : Int) * 1099511627776 ≤ (4413927988 : Int) * 24611496532089326527 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16855179433596137676 rfl
  have hBridge5 : (rup q11EdgeS000G013082F03AtanRatio) = N3.frac (4413927988) 1099511627776 := root129_rup_cert (4413927988 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G013082F03AtanUp = N3.frac (1103481997) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4413927988 : Int) * 274877906944 = (1103481997 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G013082F03AtanRatio) = q11EdgeS000G013082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G013082F03AtanH0 : Rat := ((142022980361895319991493048564340300292278554846687937766111185051810313692442230542838879606722365571165334928186889935251 : Rat) / (55 * 2 ^ 400))
def q11EdgeS000G013082F03AtanH1 : Rat := ((117478151027818676794825506743297957456813982175713901449438838031284418896524771107425348382960623 : Rat) / (165 * 2 ^ 320))
def q11EdgeS000G013082F03AtanH2 : Rat := ((19435093990404717894265925494207773822850943230142951438781501109647815651 : Rat) / (55 * 2 ^ 240))
def q11EdgeS000G013082F03AtanH3 : Rat := ((16076316502483772232108419730326873366357281456631 : Rat) / (77 * 2 ^ 160))
def q11EdgeS000G013082F03AtanH4 : Rat := ((13298008670918451124918415 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G013082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G013082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G013082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G013082F03AtanP1 : Rat := ((19482760274421872169 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G013082F03AtanP2 : Rat := ((379577947910591023745976804738976764561 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G013082F03AtanP3 : Rat := ((7395226164599037473488717611953637187637023456219951402809 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G013082F03AtanP4 : Rat := ((144079418540015352529428262631627435425087065772235738467037144649043625522721 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G013082F03AtanP5 : Rat := ((2807064771893213286418185461197199232354692902201228495019823691217184514643659961260448067051849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G013082F03AtanP6 : Rat := ((54689370025570190090679287580098019825742834129354470948749564993388823886638849440475369658153253195405646973090481 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G013082F03AtanH6_exact : hsum (-q11EdgeS000G013082F03AtanDown ^ 2) 6 0 = q11EdgeS000G013082F03AtanH6 := by
  have hBridge1 : q11EdgeS000G013082F03AtanDown = N3.frac (4413927987) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4413927987 : Int) * (4413927987 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19482760274421872169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G013082F03AtanDown * q11EdgeS000G013082F03AtanDown) = N3.frac (19482760274421872169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082F03AtanDown ^ 2) = (q11EdgeS000G013082F03AtanDown * q11EdgeS000G013082F03AtanDown) := pow_two q11EdgeS000G013082F03AtanDown
  have hBridge8 : (q11EdgeS000G013082F03AtanDown ^ 2) = N3.frac (19482760274421872169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G013082F03AtanDown ^ 2)) = N3.frac (-19482760274421872169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (19482760274421872169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G013082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G013082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G013082F03AtanH5_exact : hsum (-q11EdgeS000G013082F03AtanDown ^ 2) 5 1 = q11EdgeS000G013082F03AtanH5 := by
  have hBridge1 : q11EdgeS000G013082F03AtanDown = N3.frac (4413927987) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4413927987 : Int) * (4413927987 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19482760274421872169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G013082F03AtanDown * q11EdgeS000G013082F03AtanDown) = N3.frac (19482760274421872169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082F03AtanDown ^ 2) = (q11EdgeS000G013082F03AtanDown * q11EdgeS000G013082F03AtanDown) := pow_two q11EdgeS000G013082F03AtanDown
  have hBridge8 : (q11EdgeS000G013082F03AtanDown ^ 2) = N3.frac (19482760274421872169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G013082F03AtanDown ^ 2)) = N3.frac (-19482760274421872169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (19482760274421872169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G013082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G013082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-19482760274421872169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G013082F03AtanDown ^ 2)) * q11EdgeS000G013082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G013082F03AtanDown ^ 2)) * q11EdgeS000G013082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G013082F03AtanDown ^ 2)) * q11EdgeS000G013082F03AtanH6)) = q11EdgeS000G013082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G013082F03AtanDown ^ 2) 5 0 q11EdgeS000G013082F03AtanH6 q11EdgeS000G013082F03AtanH5 q11EdgeS000G013082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_64599af28676717a : q11EdgeS000G013082F03AtanH4 = N3.frac (13298008670918451124918415) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G013082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082F03AtanH4_exact : hsum (-q11EdgeS000G013082F03AtanDown ^ 2) 4 2 = q11EdgeS000G013082F03AtanH4 := by
  have hBridge1 : q11EdgeS000G013082F03AtanDown = N3.frac (4413927987) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4413927987 : Int) * (4413927987 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19482760274421872169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G013082F03AtanDown * q11EdgeS000G013082F03AtanDown) = N3.frac (19482760274421872169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082F03AtanDown ^ 2) = (q11EdgeS000G013082F03AtanDown * q11EdgeS000G013082F03AtanDown) := pow_two q11EdgeS000G013082F03AtanDown
  have hBridge8 : (q11EdgeS000G013082F03AtanDown ^ 2) = N3.frac (19482760274421872169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G013082F03AtanDown ^ 2)) = N3.frac (-19482760274421872169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (19482760274421872169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G013082F03AtanH4 = N3.frac (13298008670918451124918415) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_64599af28676717a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G013082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-19482760274421872169 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-19482760274421872169 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G013082F03AtanDown ^ 2)) * q11EdgeS000G013082F03AtanH5) = N3.frac (-19482760274421872169) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-19482760274421872169 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13298008670918451124918415 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G013082F03AtanDown ^ 2)) * q11EdgeS000G013082F03AtanH5)) = N3.frac (13298008670918451124918415) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13298008670918451124918415 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13298008670918451124918415 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G013082F03AtanDown ^ 2)) * q11EdgeS000G013082F03AtanH5)) = q11EdgeS000G013082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G013082F03AtanDown ^ 2) 4 1 q11EdgeS000G013082F03AtanH5 q11EdgeS000G013082F03AtanH4 q11EdgeS000G013082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c7053c01b6fb8f08 : q11EdgeS000G013082F03AtanH3 = N3.frac (16076316502483772232108419730326873366357281456631) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G013082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082F03AtanH3_exact : hsum (-q11EdgeS000G013082F03AtanDown ^ 2) 3 3 = q11EdgeS000G013082F03AtanH3 := by
  have hBridge1 : q11EdgeS000G013082F03AtanDown = N3.frac (4413927987) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4413927987 : Int) * (4413927987 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19482760274421872169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G013082F03AtanDown * q11EdgeS000G013082F03AtanDown) = N3.frac (19482760274421872169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082F03AtanDown ^ 2) = (q11EdgeS000G013082F03AtanDown * q11EdgeS000G013082F03AtanDown) := pow_two q11EdgeS000G013082F03AtanDown
  have hBridge8 : (q11EdgeS000G013082F03AtanDown ^ 2) = N3.frac (19482760274421872169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G013082F03AtanDown ^ 2)) = N3.frac (-19482760274421872169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (19482760274421872169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G013082F03AtanH3 = N3.frac (16076316502483772232108419730326873366357281456631) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c7053c01b6fb8f08
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G013082F03AtanH4 = N3.frac (13298008670918451124918415) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_64599af28676717a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-19482760274421872169 : Int) * (13298008670918451124918415 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-28786879451409733159061364605692836853788015 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G013082F03AtanDown ^ 2)) * q11EdgeS000G013082F03AtanH4) = N3.frac (-28786879451409733159061364605692836853788015) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-28786879451409733159061364605692836853788015 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16076316502483772232108419730326873366357281456631 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G013082F03AtanDown ^ 2)) * q11EdgeS000G013082F03AtanH4)) = N3.frac (16076316502483772232108419730326873366357281456631) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16076316502483772232108419730326873366357281456631 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16076316502483772232108419730326873366357281456631 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G013082F03AtanDown ^ 2)) * q11EdgeS000G013082F03AtanH4)) = q11EdgeS000G013082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G013082F03AtanDown ^ 2) 3 2 q11EdgeS000G013082F03AtanH4 q11EdgeS000G013082F03AtanH3 q11EdgeS000G013082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_4b6cf1eab9647fd7 : q11EdgeS000G013082F03AtanH2 = N3.frac (19435093990404717894265925494207773822850943230142951438781501109647815651) (((55 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G013082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082F03AtanH2_exact : hsum (-q11EdgeS000G013082F03AtanDown ^ 2) 2 4 = q11EdgeS000G013082F03AtanH2 := by
  have hBridge1 : q11EdgeS000G013082F03AtanDown = N3.frac (4413927987) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4413927987 : Int) * (4413927987 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19482760274421872169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G013082F03AtanDown * q11EdgeS000G013082F03AtanDown) = N3.frac (19482760274421872169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082F03AtanDown ^ 2) = (q11EdgeS000G013082F03AtanDown * q11EdgeS000G013082F03AtanDown) := pow_two q11EdgeS000G013082F03AtanDown
  have hBridge8 : (q11EdgeS000G013082F03AtanDown ^ 2) = N3.frac (19482760274421872169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G013082F03AtanDown ^ 2)) = N3.frac (-19482760274421872169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (19482760274421872169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G013082F03AtanH2 = N3.frac (19435093990404717894265925494207773822850943230142951438781501109647815651) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4b6cf1eab9647fd7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G013082F03AtanH3 = N3.frac (16076316502483772232108419730326873366357281456631) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c7053c01b6fb8f08
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-19482760274421872169 : Int) * (16076316502483772232108419730326873366357281456631 : Int) * (((11 * 2 ^ 240 : Nat) : Int) : Int) = (-44744431501946230069402792865970250275927097771420111233420914200377 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G013082F03AtanDown ^ 2)) * q11EdgeS000G013082F03AtanH3) = N3.frac (-44744431501946230069402792865970250275927097771420111233420914200377) (((11 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 240 : Nat) : Int) + (-44744431501946230069402792865970250275927097771420111233420914200377 : Int) * 5) * (((55 * 2 ^ 240 : Nat) : Int) : Int) = (19435093990404717894265925494207773822850943230142951438781501109647815651 : Int) * 5 * ((11 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G013082F03AtanDown ^ 2)) * q11EdgeS000G013082F03AtanH3)) = N3.frac (19435093990404717894265925494207773822850943230142951438781501109647815651) (((55 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (19435093990404717894265925494207773822850943230142951438781501109647815651 : Int) * ((55 * 2 ^ 240 : Nat) : Int) = (19435093990404717894265925494207773822850943230142951438781501109647815651 : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G013082F03AtanDown ^ 2)) * q11EdgeS000G013082F03AtanH3)) = q11EdgeS000G013082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G013082F03AtanDown ^ 2) 2 3 q11EdgeS000G013082F03AtanH3 q11EdgeS000G013082F03AtanH2 q11EdgeS000G013082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_4f69a70886689f39 : q11EdgeS000G013082F03AtanH1 = N3.frac (117478151027818676794825506743297957456813982175713901449438838031284418896524771107425348382960623) (((165 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G013082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082F03AtanH1_exact : hsum (-q11EdgeS000G013082F03AtanDown ^ 2) 1 5 = q11EdgeS000G013082F03AtanH1 := by
  have hBridge1 : q11EdgeS000G013082F03AtanDown = N3.frac (4413927987) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4413927987 : Int) * (4413927987 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19482760274421872169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G013082F03AtanDown * q11EdgeS000G013082F03AtanDown) = N3.frac (19482760274421872169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082F03AtanDown ^ 2) = (q11EdgeS000G013082F03AtanDown * q11EdgeS000G013082F03AtanDown) := pow_two q11EdgeS000G013082F03AtanDown
  have hBridge8 : (q11EdgeS000G013082F03AtanDown ^ 2) = N3.frac (19482760274421872169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G013082F03AtanDown ^ 2)) = N3.frac (-19482760274421872169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (19482760274421872169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G013082F03AtanH1 = N3.frac (117478151027818676794825506743297957456813982175713901449438838031284418896524771107425348382960623) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4f69a70886689f39
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G013082F03AtanH2 = N3.frac (19435093990404717894265925494207773822850943230142951438781501109647815651) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4b6cf1eab9647fd7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-19482760274421872169 : Int) * (19435093990404717894265925494207773822850943230142951438781501109647815651 : Int) * (((55 * 2 ^ 320 : Nat) : Int) : Int) = (-378649277125912300229032009136282111588851300666965882816799645888673803486381279188799517019 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G013082F03AtanDown ^ 2)) * q11EdgeS000G013082F03AtanH2) = N3.frac (-378649277125912300229032009136282111588851300666965882816799645888673803486381279188799517019) (((55 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 320 : Nat) : Int) + (-378649277125912300229032009136282111588851300666965882816799645888673803486381279188799517019 : Int) * 3) * (((165 * 2 ^ 320 : Nat) : Int) : Int) = (117478151027818676794825506743297957456813982175713901449438838031284418896524771107425348382960623 : Int) * 3 * ((55 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G013082F03AtanDown ^ 2)) * q11EdgeS000G013082F03AtanH2)) = N3.frac (117478151027818676794825506743297957456813982175713901449438838031284418896524771107425348382960623) (((165 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (117478151027818676794825506743297957456813982175713901449438838031284418896524771107425348382960623 : Int) * ((165 * 2 ^ 320 : Nat) : Int) = (117478151027818676794825506743297957456813982175713901449438838031284418896524771107425348382960623 : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G013082F03AtanDown ^ 2)) * q11EdgeS000G013082F03AtanH2)) = q11EdgeS000G013082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G013082F03AtanDown ^ 2) 1 4 q11EdgeS000G013082F03AtanH2 q11EdgeS000G013082F03AtanH1 q11EdgeS000G013082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_06983794b237de2f : q11EdgeS000G013082F03AtanH0 = N3.frac (142022980361895319991493048564340300292278554846687937766111185051810313692442230542838879606722365571165334928186889935251) (((55 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G013082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082F03AtanH0_exact : hsum (-q11EdgeS000G013082F03AtanDown ^ 2) 0 6 = q11EdgeS000G013082F03AtanH0 := by
  have hBridge1 : q11EdgeS000G013082F03AtanDown = N3.frac (4413927987) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4413927987 : Int) * (4413927987 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19482760274421872169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G013082F03AtanDown * q11EdgeS000G013082F03AtanDown) = N3.frac (19482760274421872169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082F03AtanDown ^ 2) = (q11EdgeS000G013082F03AtanDown * q11EdgeS000G013082F03AtanDown) := pow_two q11EdgeS000G013082F03AtanDown
  have hBridge8 : (q11EdgeS000G013082F03AtanDown ^ 2) = N3.frac (19482760274421872169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G013082F03AtanDown ^ 2)) = N3.frac (-19482760274421872169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (19482760274421872169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G013082F03AtanH0 = N3.frac (142022980361895319991493048564340300292278554846687937766111185051810313692442230542838879606722365571165334928186889935251) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_06983794b237de2f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G013082F03AtanH1 = N3.frac (117478151027818676794825506743297957456813982175713901449438838031284418896524771107425348382960623) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4f69a70886689f39
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-19482760274421872169 : Int) * (117478151027818676794825506743297957456813982175713901449438838031284418896524771107425348382960623 : Int) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (-762932884652439582505895825352795855263758919355439575079557925305518484035161791614823685215157809339530314222200429 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G013082F03AtanDown ^ 2)) * q11EdgeS000G013082F03AtanH1) = N3.frac (-762932884652439582505895825352795855263758919355439575079557925305518484035161791614823685215157809339530314222200429) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 400 : Nat) : Int) + (-762932884652439582505895825352795855263758919355439575079557925305518484035161791614823685215157809339530314222200429 : Int) * 1) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (142022980361895319991493048564340300292278554846687937766111185051810313692442230542838879606722365571165334928186889935251 : Int) * 1 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G013082F03AtanDown ^ 2)) * q11EdgeS000G013082F03AtanH1)) = N3.frac (142022980361895319991493048564340300292278554846687937766111185051810313692442230542838879606722365571165334928186889935251) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (142022980361895319991493048564340300292278554846687937766111185051810313692442230542838879606722365571165334928186889935251 : Int) * ((55 * 2 ^ 400 : Nat) : Int) = (142022980361895319991493048564340300292278554846687937766111185051810313692442230542838879606722365571165334928186889935251 : Int) * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G013082F03AtanDown ^ 2)) * q11EdgeS000G013082F03AtanH1)) = q11EdgeS000G013082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G013082F03AtanDown ^ 2) 0 5 q11EdgeS000G013082F03AtanH1 q11EdgeS000G013082F03AtanH0 q11EdgeS000G013082F03AtanH1_exact hBridge33
theorem q11EdgeS000G013082F03AtanP0_exact : (q11EdgeS000G013082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G013082F03AtanP0 := by
  have hBridge1 : q11EdgeS000G013082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G013082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_27934e6364d14aa4 : q11EdgeS000G013082F03AtanP1 = N3.frac (19482760274421872169) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G013082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082F03AtanP1_exact : (q11EdgeS000G013082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G013082F03AtanP1 := by
  have hBridge1 : q11EdgeS000G013082F03AtanP1 = N3.frac (19482760274421872169) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_27934e6364d14aa4
  have hBridge2 : q11EdgeS000G013082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G013082F03AtanDown = N3.frac (4413927987) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4413927987 : Int) * (4413927987 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19482760274421872169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G013082F03AtanDown * q11EdgeS000G013082F03AtanDown) = N3.frac (19482760274421872169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082F03AtanDown ^ 2) = (q11EdgeS000G013082F03AtanDown * q11EdgeS000G013082F03AtanDown) := pow_two q11EdgeS000G013082F03AtanDown
  have hBridge10 : (q11EdgeS000G013082F03AtanDown ^ 2) = N3.frac (19482760274421872169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (19482760274421872169 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19482760274421872169 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G013082F03AtanP0 * (q11EdgeS000G013082F03AtanDown ^ 2)) = N3.frac (19482760274421872169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19482760274421872169 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (19482760274421872169 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G013082F03AtanP0 * (q11EdgeS000G013082F03AtanDown ^ 2)) = q11EdgeS000G013082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082F03AtanDown ^ 2) 0 q11EdgeS000G013082F03AtanP0 q11EdgeS000G013082F03AtanP1 q11EdgeS000G013082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_8de4ca00ebbac6a1 : q11EdgeS000G013082F03AtanP2 = N3.frac (379577947910591023745976804738976764561) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G013082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082F03AtanP2_exact : (q11EdgeS000G013082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G013082F03AtanP2 := by
  have hBridge1 : q11EdgeS000G013082F03AtanP2 = N3.frac (379577947910591023745976804738976764561) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8de4ca00ebbac6a1
  have hBridge2 : q11EdgeS000G013082F03AtanP1 = N3.frac (19482760274421872169) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_27934e6364d14aa4
  have hBridge3 : q11EdgeS000G013082F03AtanDown = N3.frac (4413927987) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4413927987 : Int) * (4413927987 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19482760274421872169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G013082F03AtanDown * q11EdgeS000G013082F03AtanDown) = N3.frac (19482760274421872169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082F03AtanDown ^ 2) = (q11EdgeS000G013082F03AtanDown * q11EdgeS000G013082F03AtanDown) := pow_two q11EdgeS000G013082F03AtanDown
  have hBridge10 : (q11EdgeS000G013082F03AtanDown ^ 2) = N3.frac (19482760274421872169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (19482760274421872169 : Int) * (19482760274421872169 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (379577947910591023745976804738976764561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G013082F03AtanP1 * (q11EdgeS000G013082F03AtanDown ^ 2)) = N3.frac (379577947910591023745976804738976764561) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (379577947910591023745976804738976764561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (379577947910591023745976804738976764561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G013082F03AtanP1 * (q11EdgeS000G013082F03AtanDown ^ 2)) = q11EdgeS000G013082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082F03AtanDown ^ 2) 1 q11EdgeS000G013082F03AtanP1 q11EdgeS000G013082F03AtanP2 q11EdgeS000G013082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f39c4c762d6cd8f6 : q11EdgeS000G013082F03AtanP3 = N3.frac (7395226164599037473488717611953637187637023456219951402809) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G013082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082F03AtanP3_exact : (q11EdgeS000G013082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G013082F03AtanP3 := by
  have hBridge1 : q11EdgeS000G013082F03AtanP3 = N3.frac (7395226164599037473488717611953637187637023456219951402809) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f39c4c762d6cd8f6
  have hBridge2 : q11EdgeS000G013082F03AtanP2 = N3.frac (379577947910591023745976804738976764561) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8de4ca00ebbac6a1
  have hBridge3 : q11EdgeS000G013082F03AtanDown = N3.frac (4413927987) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4413927987 : Int) * (4413927987 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19482760274421872169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G013082F03AtanDown * q11EdgeS000G013082F03AtanDown) = N3.frac (19482760274421872169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082F03AtanDown ^ 2) = (q11EdgeS000G013082F03AtanDown * q11EdgeS000G013082F03AtanDown) := pow_two q11EdgeS000G013082F03AtanDown
  have hBridge10 : (q11EdgeS000G013082F03AtanDown ^ 2) = N3.frac (19482760274421872169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (379577947910591023745976804738976764561 : Int) * (19482760274421872169 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (7395226164599037473488717611953637187637023456219951402809 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G013082F03AtanP2 * (q11EdgeS000G013082F03AtanDown ^ 2)) = N3.frac (7395226164599037473488717611953637187637023456219951402809) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7395226164599037473488717611953637187637023456219951402809 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (7395226164599037473488717611953637187637023456219951402809 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G013082F03AtanP2 * (q11EdgeS000G013082F03AtanDown ^ 2)) = q11EdgeS000G013082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082F03AtanDown ^ 2) 2 q11EdgeS000G013082F03AtanP2 q11EdgeS000G013082F03AtanP3 q11EdgeS000G013082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a572836242cdd447 : q11EdgeS000G013082F03AtanP4 = N3.frac (144079418540015352529428262631627435425087065772235738467037144649043625522721) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G013082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082F03AtanP4_exact : (q11EdgeS000G013082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G013082F03AtanP4 := by
  have hBridge1 : q11EdgeS000G013082F03AtanP4 = N3.frac (144079418540015352529428262631627435425087065772235738467037144649043625522721) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a572836242cdd447
  have hBridge2 : q11EdgeS000G013082F03AtanP3 = N3.frac (7395226164599037473488717611953637187637023456219951402809) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f39c4c762d6cd8f6
  have hBridge3 : q11EdgeS000G013082F03AtanDown = N3.frac (4413927987) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4413927987 : Int) * (4413927987 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19482760274421872169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G013082F03AtanDown * q11EdgeS000G013082F03AtanDown) = N3.frac (19482760274421872169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082F03AtanDown ^ 2) = (q11EdgeS000G013082F03AtanDown * q11EdgeS000G013082F03AtanDown) := pow_two q11EdgeS000G013082F03AtanDown
  have hBridge10 : (q11EdgeS000G013082F03AtanDown ^ 2) = N3.frac (19482760274421872169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7395226164599037473488717611953637187637023456219951402809 : Int) * (19482760274421872169 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (144079418540015352529428262631627435425087065772235738467037144649043625522721 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G013082F03AtanP3 * (q11EdgeS000G013082F03AtanDown ^ 2)) = N3.frac (144079418540015352529428262631627435425087065772235738467037144649043625522721) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (144079418540015352529428262631627435425087065772235738467037144649043625522721 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (144079418540015352529428262631627435425087065772235738467037144649043625522721 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G013082F03AtanP3 * (q11EdgeS000G013082F03AtanDown ^ 2)) = q11EdgeS000G013082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082F03AtanDown ^ 2) 3 q11EdgeS000G013082F03AtanP3 q11EdgeS000G013082F03AtanP4 q11EdgeS000G013082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_2358f0cd7f892e5f : q11EdgeS000G013082F03AtanP5 = N3.frac (2807064771893213286418185461197199232354692902201228495019823691217184514643659961260448067051849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G013082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082F03AtanP5_exact : (q11EdgeS000G013082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G013082F03AtanP5 := by
  have hBridge1 : q11EdgeS000G013082F03AtanP5 = N3.frac (2807064771893213286418185461197199232354692902201228495019823691217184514643659961260448067051849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2358f0cd7f892e5f
  have hBridge2 : q11EdgeS000G013082F03AtanP4 = N3.frac (144079418540015352529428262631627435425087065772235738467037144649043625522721) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a572836242cdd447
  have hBridge3 : q11EdgeS000G013082F03AtanDown = N3.frac (4413927987) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4413927987 : Int) * (4413927987 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19482760274421872169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G013082F03AtanDown * q11EdgeS000G013082F03AtanDown) = N3.frac (19482760274421872169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082F03AtanDown ^ 2) = (q11EdgeS000G013082F03AtanDown * q11EdgeS000G013082F03AtanDown) := pow_two q11EdgeS000G013082F03AtanDown
  have hBridge10 : (q11EdgeS000G013082F03AtanDown ^ 2) = N3.frac (19482760274421872169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (144079418540015352529428262631627435425087065772235738467037144649043625522721 : Int) * (19482760274421872169 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (2807064771893213286418185461197199232354692902201228495019823691217184514643659961260448067051849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G013082F03AtanP4 * (q11EdgeS000G013082F03AtanDown ^ 2)) = N3.frac (2807064771893213286418185461197199232354692902201228495019823691217184514643659961260448067051849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2807064771893213286418185461197199232354692902201228495019823691217184514643659961260448067051849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (2807064771893213286418185461197199232354692902201228495019823691217184514643659961260448067051849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G013082F03AtanP4 * (q11EdgeS000G013082F03AtanDown ^ 2)) = q11EdgeS000G013082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082F03AtanDown ^ 2) 4 q11EdgeS000G013082F03AtanP4 q11EdgeS000G013082F03AtanP5 q11EdgeS000G013082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_15a4d1475de8f480 : q11EdgeS000G013082F03AtanP6 = N3.frac (54689370025570190090679287580098019825742834129354470948749564993388823886638849440475369658153253195405646973090481) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G013082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082F03AtanP6_exact : (q11EdgeS000G013082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G013082F03AtanP6 := by
  have hBridge1 : q11EdgeS000G013082F03AtanP6 = N3.frac (54689370025570190090679287580098019825742834129354470948749564993388823886638849440475369658153253195405646973090481) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_15a4d1475de8f480
  have hBridge2 : q11EdgeS000G013082F03AtanP5 = N3.frac (2807064771893213286418185461197199232354692902201228495019823691217184514643659961260448067051849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2358f0cd7f892e5f
  have hBridge3 : q11EdgeS000G013082F03AtanDown = N3.frac (4413927987) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4413927987 : Int) * (4413927987 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19482760274421872169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G013082F03AtanDown * q11EdgeS000G013082F03AtanDown) = N3.frac (19482760274421872169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082F03AtanDown ^ 2) = (q11EdgeS000G013082F03AtanDown * q11EdgeS000G013082F03AtanDown) := pow_two q11EdgeS000G013082F03AtanDown
  have hBridge10 : (q11EdgeS000G013082F03AtanDown ^ 2) = N3.frac (19482760274421872169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2807064771893213286418185461197199232354692902201228495019823691217184514643659961260448067051849 : Int) * (19482760274421872169 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (54689370025570190090679287580098019825742834129354470948749564993388823886638849440475369658153253195405646973090481 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G013082F03AtanP5 * (q11EdgeS000G013082F03AtanDown ^ 2)) = N3.frac (54689370025570190090679287580098019825742834129354470948749564993388823886638849440475369658153253195405646973090481) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (54689370025570190090679287580098019825742834129354470948749564993388823886638849440475369658153253195405646973090481 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (54689370025570190090679287580098019825742834129354470948749564993388823886638849440475369658153253195405646973090481 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G013082F03AtanP5 * (q11EdgeS000G013082F03AtanDown ^ 2)) = q11EdgeS000G013082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082F03AtanDown ^ 2) 5 q11EdgeS000G013082F03AtanP5 q11EdgeS000G013082F03AtanP6 q11EdgeS000G013082F03AtanP5_exact hBridge19
def q11EdgeS000G013082F03AtanSeries : QI := ⟨((9852055981416444543632923335938567834013975294633329229512456968288651364482233534513779885110789534746819092194768965409202175732587371036390551277923798171 : Rat) / (715 * 2 ^ 520)), ((9852055983648494757108857781402963296820288151687734432799923118083282578063482540301981359730431782407103278193792508880020170474405471796241925368532366181 : Rat) / (715 * 2 ^ 520))⟩
def q11EdgeS000G013082F03AtanShifted : QI := ⟨((9852055981416444543632923335938567834013975294633329229512456968288651364482233534513779885110789534746819092194768965409202175732587371036390551277923798171 : Rat) / (715 * 2 ^ 520)), ((9852055983648494757108857781402963296820288151687734432799923118083282578063482540301981359730431782407103278193792508880020170474405471796241925368532366181 : Rat) / (715 * 2 ^ 520))⟩
def q11EdgeS000G013082F03AtanPositive : QI := ⟨((73340255130480837479465877435804546851516206308231205699366916854280567244346793583708926935495816667476014905793035336201853624240679323714976600393950416211502266514656239 : Rat) / (13637542724609375 * 2 ^ 520)), ((73340255130523410458930346587548394895498453861778347643854614107484928008523617246258563011754341608745495793085542003539132660788418164476184313094605439191714975475577873 : Rat) / (13637542724609375 * 2 ^ 520))⟩
def q11EdgeS000G013082F03AtanValue : QI := ⟨((1722694921901 : Rat) / 1099511627776), ((1722694921903 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_8fef306ec66d4ce7 : q11EdgeS000G013082F03AtanSeries.lo = N3.frac (9852055981416444543632923335938567834013975294633329229512456968288651364482233534513779885110789534746819092194768965409202175732587371036390551277923798171) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G013082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f5304c64abc6488e : q11EdgeS000G013082F03AtanSeries.hi = N3.frac (9852055983648494757108857781402963296820288151687734432799923118083282578063482540301981359730431782407103278193792508880020170474405471796241925368532366181) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G013082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082F03AtanSeries_exact : atser q11EdgeS000G013082F03AtanRatio = q11EdgeS000G013082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G013082F03AtanRatio q11EdgeS000G013082F03AtanDown q11EdgeS000G013082F03AtanUp q11EdgeS000G013082F03AtanH0 q11EdgeS000G013082F03AtanP6 q11EdgeS000G013082F03AtanSeries
    q11EdgeS000G013082F03AtanDown_exact q11EdgeS000G013082F03AtanUp_exact q11EdgeS000G013082F03AtanH0_exact q11EdgeS000G013082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G013082F03AtanDown = N3.frac (4413927987) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G013082F03AtanUp = N3.frac (1103481997) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G013082F03AtanH0 = N3.frac (142022980361895319991493048564340300292278554846687937766111185051810313692442230542838879606722365571165334928186889935251) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_06983794b237de2f
  have hBridge7 : q11EdgeS000G013082F03AtanP6 = N3.frac (54689370025570190090679287580098019825742834129354470948749564993388823886638849440475369658153253195405646973090481) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_15a4d1475de8f480
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (4413927987 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4413927987 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G013082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (4413927987 : Int) * (142022980361895319991493048564340300292278554846687937766111185051810313692442230542838879606722365571165334928186889935251 : Int) * (((55 * 2 ^ 440 : Nat) : Int) : Int) = (626879207816521141274771768974091821652072593237710382761152419853921588622320071773742733127835402733411912043752748651693006769737 : Int) * 1099511627776 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G013082F03AtanDown * q11EdgeS000G013082F03AtanH0) = N3.frac (626879207816521141274771768974091821652072593237710382761152419853921588622320071773742733127835402733411912043752748651693006769737) (((55 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (4413927987 : Int) * (54689370025570190090679287580098019825742834129354470948749564993388823886638849440475369658153253195405646973090481 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (241394940947263167674159375291016153912127158628256477564264147578394399726249332906793524718293267014298164992365909969191747 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G013082F03AtanDown * q11EdgeS000G013082F03AtanP6) = N3.frac (241394940947263167674159375291016153912127158628256477564264147578394399726249332906793524718293267014298164992365909969191747) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (241394940947263167674159375291016153912127158628256477564264147578394399726249332906793524718293267014298164992365909969191747 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (241394940947263167674159375291016153912127158628256477564264147578394399726249332906793524718293267014298164992365909969191747 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G013082F03AtanDown * q11EdgeS000G013082F03AtanP6) / (13 : Rat)) = N3.frac (241394940947263167674159375291016153912127158628256477564264147578394399726249332906793524718293267014298164992365909969191747) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : ((626879207816521141274771768974091821652072593237710382761152419853921588622320071773742733127835402733411912043752748651693006769737 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (241394940947263167674159375291016153912127158628256477564264147578394399726249332906793524718293267014298164992365909969191747 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (9852055981416444543632923335938567834013975294633329229512456968288651364482233534513779885110789534746819092194768965409202175732587371036390551277923798171 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G013082F03AtanDown * q11EdgeS000G013082F03AtanH0) - ((q11EdgeS000G013082F03AtanDown * q11EdgeS000G013082F03AtanP6) / (13 : Rat))) = N3.frac (9852055981416444543632923335938567834013975294633329229512456968288651364482233534513779885110789534746819092194768965409202175732587371036390551277923798171) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt37 : ((626879207816521141274771768974091821652072593237710382761152419853921588622320071773742733127835402733411912043752748651693006769737 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (241394940947263167674159375291016153912127158628256477564264147578394399726249332906793524718293267014298164992365909969191747 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (9852055981416444543632923335965121277518174243077486760794468745218985351931341747045848941344412918716706518814516253128214435104160169185550801374534890341 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G013082F03AtanDown * q11EdgeS000G013082F03AtanH0) + ((q11EdgeS000G013082F03AtanDown * q11EdgeS000G013082F03AtanP6) / (13 : Rat))) = N3.frac (9852055981416444543632923335965121277518174243077486760794468745218985351931341747045848941344412918716706518814516253128214435104160169185550801374534890341) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1103481997 : Int) * 1099511627776 - (4413927987 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G013082F03AtanUp - q11EdgeS000G013082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt47 : ((9852055981416444543632923335965121277518174243077486760794468745218985351931341747045848941344412918716706518814516253128214435104160169185550801374534890341 : Int) * 1099511627776 + (1 : Int) * ((715 * 2 ^ 520 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (9852055983648494757108857781402963296820288151687734432799923118083282578063482540301981359730431782407103278193792508880020170474405471796241925368532366181 : Int) * ((715 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G013082F03AtanDown * q11EdgeS000G013082F03AtanH0) + ((q11EdgeS000G013082F03AtanDown * q11EdgeS000G013082F03AtanP6) / (13 : Rat))) + (q11EdgeS000G013082F03AtanUp - q11EdgeS000G013082F03AtanDown)) = N3.frac (9852055983648494757108857781402963296820288151687734432799923118083282578063482540301981359730431782407103278193792508880020170474405471796241925368532366181) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G013082F03AtanSeries.lo = N3.frac (9852055981416444543632923335938567834013975294633329229512456968288651364482233534513779885110789534746819092194768965409202175732587371036390551277923798171) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8fef306ec66d4ce7
  have hBridge52 : q11EdgeS000G013082F03AtanSeries.hi = N3.frac (9852055983648494757108857781402963296820288151687734432799923118083282578063482540301981359730431782407103278193792508880020170474405471796241925368532366181) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f5304c64abc6488e
  have hInt53 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt54 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt55 : (9852055981416444543632923335938567834013975294633329229512456968288651364482233534513779885110789534746819092194768965409202175732587371036390551277923798171 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (9852055981416444543632923335938567834013975294633329229512456968288651364482233534513779885110789534746819092194768965409202175732587371036390551277923798171 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G013082F03AtanDown * q11EdgeS000G013082F03AtanH0) - ((q11EdgeS000G013082F03AtanDown * q11EdgeS000G013082F03AtanP6) / (13 : Rat))) = q11EdgeS000G013082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt58 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt59 : (9852055983648494757108857781402963296820288151687734432799923118083282578063482540301981359730431782407103278193792508880020170474405471796241925368532366181 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (9852055983648494757108857781402963296820288151687734432799923118083282578063482540301981359730431782407103278193792508880020170474405471796241925368532366181 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G013082F03AtanDown * q11EdgeS000G013082F03AtanH0) + ((q11EdgeS000G013082F03AtanDown * q11EdgeS000G013082F03AtanP6) / (13 : Rat))) + (q11EdgeS000G013082F03AtanUp - q11EdgeS000G013082F03AtanDown)) = q11EdgeS000G013082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_7a6120cf1929d359 : q11EdgeS000G013082F03AtanShifted.lo = N3.frac (9852055981416444543632923335938567834013975294633329229512456968288651364482233534513779885110789534746819092194768965409202175732587371036390551277923798171) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G013082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f0f9b3bc78fc852b : q11EdgeS000G013082F03AtanShifted.hi = N3.frac (9852055983648494757108857781402963296820288151687734432799923118083282578063482540301981359730431782407103278193792508880020170474405471796241925368532366181) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G013082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082F03AtanShifted_exact : atanS q11EdgeS000G013082F03AtanReduced = q11EdgeS000G013082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G013082F03AtanReduced q11EdgeS000G013082F03AtanRatio q11EdgeS000G013082F03AtanIndex q11EdgeS000G013082F03AtanSeries q11EdgeS000G013082F03AtanShifted
    q11EdgeS000G013082F03AtanIndex_exact q11EdgeS000G013082F03AtanRatio_exact q11EdgeS000G013082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G013082F03AtanSeries.lo = N3.frac (9852055981416444543632923335938567834013975294633329229512456968288651364482233534513779885110789534746819092194768965409202175732587371036390551277923798171) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8fef306ec66d4ce7
  have hBridge5 : q11EdgeS000G013082F03AtanSeries.hi = N3.frac (9852055983648494757108857781402963296820288151687734432799923118083282578063482540301981359730431782407103278193792508880020170474405471796241925368532366181) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f5304c64abc6488e
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt8 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt9 : ((0 : Int) * ((715 * 2 ^ 520 : Nat) : Int) + (9852055981416444543632923335938567834013975294633329229512456968288651364482233534513779885110789534746819092194768965409202175732587371036390551277923798171 : Int) * 1) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (9852055981416444543632923335938567834013975294633329229512456968288651364482233534513779885110789534746819092194768965409202175732587371036390551277923798171 : Int) * 1 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G013082F03AtanSeries.lo) = N3.frac (9852055981416444543632923335938567834013975294633329229512456968288651364482233534513779885110789534746819092194768965409202175732587371036390551277923798171) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt13 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt14 : ((0 : Int) * ((715 * 2 ^ 520 : Nat) : Int) + (9852055983648494757108857781402963296820288151687734432799923118083282578063482540301981359730431782407103278193792508880020170474405471796241925368532366181 : Int) * 1) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (9852055983648494757108857781402963296820288151687734432799923118083282578063482540301981359730431782407103278193792508880020170474405471796241925368532366181 : Int) * 1 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G013082F03AtanSeries.hi) = N3.frac (9852055983648494757108857781402963296820288151687734432799923118083282578063482540301981359730431782407103278193792508880020170474405471796241925368532366181) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G013082F03AtanShifted.lo = N3.frac (9852055981416444543632923335938567834013975294633329229512456968288651364482233534513779885110789534746819092194768965409202175732587371036390551277923798171) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7a6120cf1929d359
  have hBridge17 : q11EdgeS000G013082F03AtanShifted.hi = N3.frac (9852055983648494757108857781402963296820288151687734432799923118083282578063482540301981359730431782407103278193792508880020170474405471796241925368532366181) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f0f9b3bc78fc852b
  have hInt18 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt19 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt20 : (9852055981416444543632923335938567834013975294633329229512456968288651364482233534513779885110789534746819092194768965409202175732587371036390551277923798171 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (9852055981416444543632923335938567834013975294633329229512456968288651364482233534513779885110789534746819092194768965409202175732587371036390551277923798171 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G013082F03AtanSeries.lo) = q11EdgeS000G013082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt23 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt24 : (9852055983648494757108857781402963296820288151687734432799923118083282578063482540301981359730431782407103278193792508880020170474405471796241925368532366181 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (9852055983648494757108857781402963296820288151687734432799923118083282578063482540301981359730431782407103278193792508880020170474405471796241925368532366181 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G013082F03AtanSeries.hi) = q11EdgeS000G013082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G013082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_9ea65b38ebf184b7 : q11EdgeS000G013082F03AtanPositive.lo = N3.frac (73340255130480837479465877435804546851516206308231205699366916854280567244346793583708926935495816667476014905793035336201853624240679323714976600393950416211502266514656239) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G013082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c36eddab4700d571 : q11EdgeS000G013082F03AtanPositive.hi = N3.frac (73340255130523410458930346587548394895498453861778347643854614107484928008523617246258563011754341608745495793085542003539132660788418164476184313094605439191714975475577873) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G013082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082F03AtanPositive_exact : atanP q11EdgeS000G013082F03AtanMagnitude = q11EdgeS000G013082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G013082F03AtanMagnitude q11EdgeS000G013082F03AtanReduced q11EdgeS000G013082F03AtanShifted q11EdgeS000G013082F03AtanPositive
    q11EdgeS000G013082F03AtanReduced_exact q11EdgeS000G013082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G013082F03AtanMagnitude = N3.frac (24611496532089326527) (98801477500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (98801477500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98801477499999999 rfl
  have hInt7 : (1 : Int) * 98801477500000000 < (24611496532089326527 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24512695054589326526 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G013082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G013082F03AtanShifted.lo = N3.frac (9852055981416444543632923335938567834013975294633329229512456968288651364482233534513779885110789534746819092194768965409202175732587371036390551277923798171) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7a6120cf1929d359
  have hBridge24 : q11EdgeS000G013082F03AtanShifted.hi = N3.frac (9852055983648494757108857781402963296820288151687734432799923118083282578063482540301981359730431782407103278193792508880020170474405471796241925368532366181) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f0f9b3bc78fc852b
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt33 : ((157079632679489661923 : Int) * ((715 * 2 ^ 520 : Nat) : Int) - (9852055983648494757108857781402963296820288151687734432799923118083282578063482540301981359730431782407103278193792508880020170474405471796241925368532366181 : Int) * 100000000000000000000) * (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) = (73340255130480837479465877435804546851516206308231205699366916854280567244346793583708926935495816667476014905793035336201853624240679323714976600393950416211502266514656239 : Int) * 100000000000000000000 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G013082F03AtanShifted.hi) = N3.frac (73340255130480837479465877435804546851516206308231205699366916854280567244346793583708926935495816667476014905793035336201853624240679323714976600393950416211502266514656239) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt42 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt43 : ((314159265358979323847 : Int) * ((715 * 2 ^ 520 : Nat) : Int) - (9852055981416444543632923335938567834013975294633329229512456968288651364482233534513779885110789534746819092194768965409202175732587371036390551277923798171 : Int) * 200000000000000000000) * (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) = (73340255130523410458930346587548394895498453861778347643854614107484928008523617246258563011754341608745495793085542003539132660788418164476184313094605439191714975475577873 : Int) * 200000000000000000000 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G013082F03AtanShifted.lo) = N3.frac (73340255130523410458930346587548394895498453861778347643854614107484928008523617246258563011754341608745495793085542003539132660788418164476184313094605439191714975475577873) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G013082F03AtanPositive.lo = N3.frac (73340255130480837479465877435804546851516206308231205699366916854280567244346793583708926935495816667476014905793035336201853624240679323714976600393950416211502266514656239) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9ea65b38ebf184b7
  have hBridge46 : q11EdgeS000G013082F03AtanPositive.hi = N3.frac (73340255130523410458930346587548394895498453861778347643854614107484928008523617246258563011754341608745495793085542003539132660788418164476184313094605439191714975475577873) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c36eddab4700d571
  have hInt47 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt48 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt49 : (73340255130480837479465877435804546851516206308231205699366916854280567244346793583708926935495816667476014905793035336201853624240679323714976600393950416211502266514656239 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) = (73340255130480837479465877435804546851516206308231205699366916854280567244346793583708926935495816667476014905793035336201853624240679323714976600393950416211502266514656239 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G013082F03AtanShifted.hi) = q11EdgeS000G013082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt52 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt53 : (73340255130523410458930346587548394895498453861778347643854614107484928008523617246258563011754341608745495793085542003539132660788418164476184313094605439191714975475577873 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) = (73340255130523410458930346587548394895498453861778347643854614107484928008523617246258563011754341608745495793085542003539132660788418164476184313094605439191714975475577873 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G013082F03AtanShifted.lo) = q11EdgeS000G013082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G013082F03AtanValue_exact : atanI q11EdgeS000G013082F03AtanArgument = q11EdgeS000G013082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G013082F03AtanArgument q11EdgeS000G013082F03AtanMagnitude q11EdgeS000G013082F03AtanPositive q11EdgeS000G013082F03AtanValue
    q11EdgeS000G013082F03AtanMagnitude_exact q11EdgeS000G013082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G013082F03AtanArgument = N3.frac (24611496532089326527) (98801477500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (98801477500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98801477499999999 rfl
  have hInt7 : (0 : Int) * 98801477500000000 ≤ (24611496532089326527 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24611496532089326527 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G013082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G013082F03AtanPositive.lo = N3.frac (73340255130480837479465877435804546851516206308231205699366916854280567244346793583708926935495816667476014905793035336201853624240679323714976600393950416211502266514656239) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9ea65b38ebf184b7
  have hBridge10 : q11EdgeS000G013082F03AtanPositive.hi = N3.frac (73340255130523410458930346587548394895498453861778347643854614107484928008523617246258563011754341608745495793085542003539132660788418164476184313094605439191714975475577873) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c36eddab4700d571
  have hInt11 : 0 < ((13637542724609375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt12 : (1722694921901 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) ≤ (73340255130480837479465877435804546851516206308231205699366916854280567244346793583708926935495816667476014905793035336201853624240679323714976600393950416211502266514656239 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 40233123276528638276207570347337449876518652367103941185283739795585970171890959075922681070735938605939848931781134662040464826603957948344711714011559349843059503964094464 rfl
  have hInt13 : (73340255130480837479465877435804546851516206308231205699366916854280567244346793583708926935495816667476014905793035336201853624240679323714976600393950416211502266514656239 : Int) * 1099511627776 < ((1722694921901 : Int)+1) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 6576362416386190464981042317297218000179328891311885304327326768188743116695887058908081249524490841317830651242974353391341942002203172317886230516517450156940496035905535 rfl
  have hBridge14 : (rdn q11EdgeS000G013082F03AtanPositive.lo) = N3.frac (1722694921901) 1099511627776 := root129_rdn_cert (1722694921901 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((13637542724609375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt16 : ((1722694921903 : Int)-1) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) < (73340255130523410458930346587548394895498453861778347643854614107484928008523617246258563011754341608745495793085542003539132660788418164476184313094605439191714975475577873 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 40233123533866507324635269515617430847432433244881951972283409033417910786568605544516344722377239416186968600101630727933986395492547934825067107887844818188546876477800447 rfl
  have hInt17 : (73340255130523410458930346587548394895498453861778347643854614107484928008523617246258563011754341608745495793085542003539132660788418164476184313094605439191714975475577873 : Int) * 1099511627776 ≤ (1722694921903 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 6576362159048321416553343149017237029265548013533874517327657530356802502018240590314417597883190031070710982922478287497820373113613185837530836640231981811453123522199552 rfl
  have hBridge18 : (rup q11EdgeS000G013082F03AtanPositive.hi) = N3.frac (1722694921903) 1099511627776 := root129_rup_cert (1722694921903 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G013082F03AtanValue.lo = N3.frac (1722694921901) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G013082F03AtanValue.hi = N3.frac (1722694921903) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1722694921901 : Int) * 1099511627776 = (1722694921901 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G013082F03AtanPositive.lo) = q11EdgeS000G013082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1722694921903 : Int) * 1099511627776 = (1722694921903 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G013082F03AtanPositive.hi) = q11EdgeS000G013082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G013082F03 : EV := ⟨⟨((5080063614209 : Rat) / 1099511627776), ((635007951777 : Rat) / 137438953472)⟩, ⟨((3905461255119 : Rat) / 2199023255552), ((3905461255121 : Rat) / 2199023255552)⟩, ⟨((1722694921901 : Rat) / 1099511627776), ((1722694921903 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G013082F03AtU_exact : edge q11EdgeS000G013082F03U q11EdgeS000G013082Y = q11EdgeS000G013082F03 := by
  refine q11Edge082_exact q11EdgeS000G013082F03U q11EdgeS000G013082Y q11EdgeS000G013082F03LogArgument q11EdgeS000G013082F03AtanArgument q11EdgeS000G013082F03LogValue q11EdgeS000G013082F03AtanValue q11EdgeS000G013082F03
    q11EdgeS000G013082F03LogArgument_exact q11EdgeS000G013082F03AtanArgument_exact q11EdgeS000G013082F03LogValue_exact q11EdgeS000G013082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G013082F03U = N3.frac (73834489596267979581) (12501340258005845000) := rfl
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
  have hInt18 : (0 : Int) * 12501340258005845000 ≤ (73834489596267979581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 73834489596267979581 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G013082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (2500268051601169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2500268051601168 rfl
  have hInt22 : (0 : Int) * 2500268051601169 ≤ (59280886500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59280886500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G013082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G013082F03LogValue.lo = N3.frac (3905461255119) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G013082F03LogValue.hi = N3.frac (3905461255121) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3905461255119 : Int) * (2199023255552 : Int) = (3905461255119 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082F03LogValue.lo) = N3.frac (3905461255119) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3905461255121 : Int) * (2199023255552 : Int) = (3905461255121 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082F03LogValue.hi) = N3.frac (3905461255121) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G013082F03AtanValue.lo = N3.frac (1722694921901) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G013082F03AtanValue.hi = N3.frac (1722694921903) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3905461255119 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1706437999567 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082F03LogValue.lo) - (1 : Rat)) = N3.frac (1706437999567) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (12501340258005845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (27490737952923292903344701440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (73834489596267979581 : Int) * (1706437999567 : Int) * (27490737952923292903344701440000 : Int) = (125993978725706004545058442841427 : Int) * 12501340258005845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G013082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082F03LogValue.lo) - (1 : Rat))) = N3.frac (125993978725706004545058442841427) (27490737952923292903344701440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (2500268051601169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (85908556102885290322952192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (59280886500000 : Int) * (1722694921901 : Int) * (85908556102885290322952192 : Int) = (3191340066854360788640625 : Int) * 2500268051601169 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G013082Y * q11EdgeS000G013082F03AtanValue.lo) = N3.frac (3191340066854360788640625) (85908556102885290322952192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (27490737952923292903344701440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (85908556102885290322952192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (27490737952923292903344701440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((125993978725706004545058442841427 : Int) * 85908556102885290322952192 + (3191340066854360788640625 : Int) * 27490737952923292903344701440000) * (27490737952923292903344701440000 : Int) = (127015207547099399997423442841427 : Int) * 27490737952923292903344701440000 * 85908556102885290322952192 := rfl
  have hBridge57 : ((q11EdgeS000G013082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G013082Y * q11EdgeS000G013082F03AtanValue.lo)) = N3.frac (127015207547099399997423442841427) (27490737952923292903344701440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3905461255121 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1706437999569 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082F03LogValue.hi) - (1 : Rat)) = N3.frac (1706437999569) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (12501340258005845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1617102232524899582549688320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (73834489596267979581 : Int) * (1706437999569 : Int) * (1617102232524899582549688320000 : Int) = (7411410513285510207308881105917 : Int) * 12501340258005845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G013082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082F03LogValue.hi) - (1 : Rat))) = N3.frac (7411410513285510207308881105917) (1617102232524899582549688320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (2500268051601169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (85908556102885290322952192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (59280886500000 : Int) * (1722694921903 : Int) * (85908556102885290322952192 : Int) = (3191340066858065844046875 : Int) * 2500268051601169 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G013082Y * q11EdgeS000G013082F03AtanValue.hi) = N3.frac (3191340066858065844046875) (85908556102885290322952192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1617102232524899582549688320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (85908556102885290322952192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (27490737952923292903344701440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((7411410513285510207308881105917 : Int) * 85908556102885290322952192 + (3191340066858065844046875 : Int) * 1617102232524899582549688320000) * (27490737952923292903344701440000 : Int) = (127015207547248254594345978800589 : Int) * 1617102232524899582549688320000 * 85908556102885290322952192 := rfl
  have hBridge77 : ((q11EdgeS000G013082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G013082Y * q11EdgeS000G013082F03AtanValue.hi)) = N3.frac (127015207547248254594345978800589) (27490737952923292903344701440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (27490737952923292903344701440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5080063614209 : Int) * 27490737952923292903344701440000 ≤ (127015207547099399997423442841427 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17712034933174942683048655716352 rfl
  have hInt80 : (127015207547099399997423442841427 : Int) * 1099511627776 < ((5080063614209 : Int)+1) * 27490737952923292903344701440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9778703019748350220296045723647 rfl
  have hBridge81 : (rdn ((q11EdgeS000G013082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G013082Y * q11EdgeS000G013082F03AtanValue.lo))) = N3.frac (5080063614209) 1099511627776 := root129_rdn_cert (5080063614209 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (27490737952923292903344701440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5080063614216 : Int)-1) * 27490737952923292903344701440000 < (127015207547248254594345978800589 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16434967379873057899084527960063 rfl
  have hInt84 : (127015207547248254594345978800589 : Int) * 1099511627776 ≤ (5080063614216 : Int) * 27490737952923292903344701440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11055770573050235004260173479936 rfl
  have hBridge85 : (rup ((q11EdgeS000G013082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G013082Y * q11EdgeS000G013082F03AtanValue.hi))) = N3.frac (5080063614216) 1099511627776 := root129_rup_cert (5080063614216 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G013082F03.g.lo = N3.frac (5080063614209) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5080063614209 : Int) * 1099511627776 = (5080063614209 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G013082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G013082Y * q11EdgeS000G013082F03AtanValue.lo))) = q11EdgeS000G013082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G013082F03.g.hi = N3.frac (635007951777) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5080063614216 : Int) * 137438953472 = (635007951777 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G013082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G013082Y * q11EdgeS000G013082F03AtanValue.hi))) = q11EdgeS000G013082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G013082F03.l.lo = N3.frac (3905461255119) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3905461255119 : Int) * 2199023255552 = (3905461255119 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082F03LogValue.lo) = q11EdgeS000G013082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G013082F03.l.hi = N3.frac (3905461255121) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3905461255121 : Int) * 2199023255552 = (3905461255121 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082F03LogValue.hi) = q11EdgeS000G013082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G013082F03.a.lo = N3.frac (1722694921901) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1722694921901 : Int) * 1099511627776 = (1722694921901 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G013082F03AtanValue.lo = q11EdgeS000G013082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G013082F03.a.hi = N3.frac (1722694921903) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1722694921903 : Int) * 1099511627776 = (1722694921903 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G013082F03AtanValue.hi = q11EdgeS000G013082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G013082F03_exact : edge (q11EdgeS000G013082X + frequencyEdge 3) q11EdgeS000G013082Y = q11EdgeS000G013082F03 := by
  rw [q11EdgeS000G013082F03U_exact]
  exact q11EdgeS000G013082F03AtU_exact

end Li2Lean.P0.Q11Data
end
