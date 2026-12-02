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
def q11EdgeS003G005082E2U : Rat := ((19317684133314355489 : Rat) / 50466150063568805000)
def q11EdgeS003G005082E2LogArgument : Rat := ((495399797692563716798052331447464429121 : Rat) / 2546832302238645700942492969128025000000)
def q11EdgeS003G005082E2AtanArgument : Rat := ((19317684133314355489 : Rat) / 11055626505000000000)
theorem q11EdgeS003G005082E2U_exact : q11EdgeS003G005082X - 2 = q11EdgeS003G005082E2U := by
  have hBridge1 : q11EdgeS003G005082X = N3.frac (120249984260451965489) (50466150063568805000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (50466150063568805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (50466150063568805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((120249984260451965489 : Int) * 1 - (2 : Int) * 50466150063568805000) * (50466150063568805000 : Int) = (19317684133314355489 : Int) * 50466150063568805000 * 1 := rfl
  have hBridge7 : (q11EdgeS003G005082X - (2 : Rat)) = N3.frac (19317684133314355489) (50466150063568805000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G005082E2U = N3.frac (19317684133314355489) (50466150063568805000) := rfl
  have hInt9 : (50466150063568805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (50466150063568805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (19317684133314355489 : Int) * 50466150063568805000 = (19317684133314355489 : Int) * 50466150063568805000 := rfl
  have hBridge12 : (q11EdgeS003G005082X - (2 : Rat)) = q11EdgeS003G005082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G005082E2LogArgument_exact : q11EdgeS003G005082E2U ^ 2 + q11EdgeS003G005082Y ^ 2 = q11EdgeS003G005082E2LogArgument := by
  have hBridge1 : q11EdgeS003G005082E2U = N3.frac (19317684133314355489) (50466150063568805000) := rfl
  have hInt2 : (50466150063568805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (50466150063568805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2546832302238645700942492969128025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19317684133314355489 : Int) * (19317684133314355489 : Int) * (2546832302238645700942492969128025000000 : Int) = (373172920274505201773052331447464429121 : Int) * 50466150063568805000 * 50466150063568805000 := rfl
  have hBridge6 : (q11EdgeS003G005082E2U * q11EdgeS003G005082E2U) = N3.frac (373172920274505201773052331447464429121) (2546832302238645700942492969128025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082E2U ^ 2) = (q11EdgeS003G005082E2U * q11EdgeS003G005082E2U) := pow_two q11EdgeS003G005082E2U
  have hBridge8 : (q11EdgeS003G005082E2U ^ 2) = N3.frac (373172920274505201773052331447464429121) (2546832302238645700942492969128025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((373172920274505201773052331447464429121 : Int) * 101873292089545828037699718765121 + (4889075096722340601000000000000 : Int) * 2546832302238645700942492969128025000000) * (2546832302238645700942492969128025000000 : Int) = (495399797692563716798052331447464429121 : Int) * 2546832302238645700942492969128025000000 * 101873292089545828037699718765121 := rfl
  have hBridge21 : ((q11EdgeS003G005082E2U ^ 2) + (q11EdgeS003G005082Y ^ 2)) = N3.frac (495399797692563716798052331447464429121) (2546832302238645700942492969128025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G005082E2LogArgument = N3.frac (495399797692563716798052331447464429121) (2546832302238645700942492969128025000000) := rfl
  have hInt23 : (2546832302238645700942492969128025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2546832302238645700942492969128025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (495399797692563716798052331447464429121 : Int) * 2546832302238645700942492969128025000000 = (495399797692563716798052331447464429121 : Int) * 2546832302238645700942492969128025000000 := rfl
  have hBridge26 : ((q11EdgeS003G005082E2U ^ 2) + (q11EdgeS003G005082Y ^ 2)) = q11EdgeS003G005082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G005082E2AtanArgument_exact : q11EdgeS003G005082E2U / q11EdgeS003G005082Y = q11EdgeS003G005082E2AtanArgument := by
  have hBridge1 : q11EdgeS003G005082E2U = N3.frac (19317684133314355489) (50466150063568805000) := rfl
  have hBridge2 : q11EdgeS003G005082Y = N3.frac (2211125301000000) (10093230012713761) := rfl
  have hInt3 : (50466150063568805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (10093230012713761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11055626505000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2211125301000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (19317684133314355489 : Int) * 10093230012713761 * (11055626505000000000 : Int) = (19317684133314355489 : Int) * 50466150063568805000 * (2211125301000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G005082E2U / q11EdgeS003G005082Y) = N3.frac (19317684133314355489) (11055626505000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G005082E2AtanArgument = N3.frac (19317684133314355489) (11055626505000000000) := rfl
  have hInt10 : (11055626505000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (11055626505000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19317684133314355489 : Int) * 11055626505000000000 = (19317684133314355489 : Int) * 11055626505000000000 := rfl
  have hBridge13 : (q11EdgeS003G005082E2U / q11EdgeS003G005082Y) = q11EdgeS003G005082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G005082E2LogK : Int := -2
def q11EdgeS003G005082E2LogDown : Rat := ((427745350553 : Rat) / 549755813888)
def q11EdgeS003G005082E2LogUp : Rat := ((855490701107 : Rat) / 1099511627776)
def q11EdgeS003G005082E2LogY : Rat := ((-122010463335 : Rat) / 977501164441)
theorem q11EdgeS003G005082E2LogK_exact : logRed q11EdgeS003G005082E2LogArgument = q11EdgeS003G005082E2LogK := by
  have hBridge1 : q11EdgeS003G005082E2LogArgument = N3.frac (495399797692563716798052331447464429121) (2546832302238645700942492969128025000000) := rfl
  have hInt2 : (2546832302238645700942492969128025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (268480589639260548580084486034446177281 : Int) * 495399797692563716798052331447464429121 + (-52223787830380247624457964739312641097 : Int) * 2546832302238645700942492969128025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G005082E2LogArgument.num = (495399797692563716798052331447464429121 : Int) ∧ q11EdgeS003G005082E2LogArgument.den = (2546832302238645700942492969128025000000 : Nat) := N3.canonical hInt2 (268480589639260548580084486034446177281) (-52223787830380247624457964739312641097) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 128 ≤ 495399797692563716798052331447464429121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (495399797692563716798052331447464429121 : Nat) < 2 ^ (128 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 495399797692563716798052331447464429121 = 128 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 130 ≤ 2546832302238645700942492969128025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (2546832302238645700942492969128025000000 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 2546832302238645700942492969128025000000 = 130 := N3.log2 hInt8 hInt9
  have hInt11 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt12 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge13 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge13]
  have hBridge16 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge15
  have hBridge17 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge16.trans hBridge14
  have hInt18 : (2546832302238645700942492969128025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (636708075559661425235623242282006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (495399797692563716798052331447464429121 : Int) * 4 * (636708075559661425235623242282006250000 : Int) = (495399797692563716798052331447464429121 : Int) * 2546832302238645700942492969128025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS003G005082E2LogArgument / pow2z (-2 : Int)) = N3.frac (495399797692563716798052331447464429121) (636708075559661425235623242282006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hBridge24 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge25 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := rfl
  have hBridge31 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge24 hBridge25).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
  have hBridge32 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge33 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt34 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := rfl
  have hBridge39 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge33).trans (N3.div hInt34 hInt37 hInt35 hInt36 hInt38)
  have hInt40 : 0 < (636708075559661425235623242282006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 636708075559661425235623242282006249999 rfl
  have hInt41 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt42 : (495399797692563716798052331447464429121 : Int) * 3 ≤ (4 : Int) * 636708075559661425235623242282006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1060632909160954550548335974785631712637 rfl
  have hBridge43 : (q11EdgeS003G005082E2LogArgument / pow2z (-2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : 0 < (636708075559661425235623242282006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 636708075559661425235623242282006249999 rfl
  have hInt46 : (2 : Int) * 636708075559661425235623242282006250000 ≤ (495399797692563716798052331447464429121 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 212783241958368299922910509778380787363 rfl
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G005082E2LogArgument / pow2z (-2 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (128 : Int) - 130 = -2 := rfl
  have he : (Nat.log2 q11EdgeS003G005082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G005082E2LogArgument.den : Int) = -2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 495399797692563716798052331447464429121 : Int) - (Nat.log2 2546832302238645700942492969128025000000 : Int)) = -2
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS003G005082E2LogArgument (-2) he hBridge43 hBridge47
theorem q11EdgeS003G005082E2LogDown_exact : rdn (q11EdgeS003G005082E2LogArgument / pow2z q11EdgeS003G005082E2LogK) = q11EdgeS003G005082E2LogDown := by
  have hInt1 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt2 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS003G005082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS003G005082E2LogK]
  have hBridge9 : pow2z q11EdgeS003G005082E2LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS003G005082E2LogArgument = N3.frac (495399797692563716798052331447464429121) (2546832302238645700942492969128025000000) := rfl
  have hInt11 : (2546832302238645700942492969128025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (636708075559661425235623242282006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (495399797692563716798052331447464429121 : Int) * 4 * (636708075559661425235623242282006250000 : Int) = (495399797692563716798052331447464429121 : Int) * 2546832302238645700942492969128025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS003G005082E2LogArgument / pow2z q11EdgeS003G005082E2LogK) = N3.frac (495399797692563716798052331447464429121) (636708075559661425235623242282006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (636708075559661425235623242282006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (855490701106 : Int) * 636708075559661425235623242282006250000 ≤ (495399797692563716798052331447464429121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 465045060416664829531058509915374364896 rfl
  have hInt19 : (495399797692563716798052331447464429121 : Int) * 1099511627776 < ((855490701106 : Int)+1) * 636708075559661425235623242282006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 171663015142996595704564732366631885103 rfl
  have hBridge20 : (rdn (q11EdgeS003G005082E2LogArgument / pow2z q11EdgeS003G005082E2LogK)) = N3.frac (855490701106) 1099511627776 := root129_rdn_cert (855490701106 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS003G005082E2LogDown = N3.frac (427745350553) (549755813888) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (855490701106 : Int) * 549755813888 = (427745350553 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS003G005082E2LogArgument / pow2z q11EdgeS003G005082E2LogK)) = q11EdgeS003G005082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS003G005082E2LogUp_exact : rup (q11EdgeS003G005082E2LogArgument / pow2z q11EdgeS003G005082E2LogK) = q11EdgeS003G005082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge8 : ((1 : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt10 : (-(-2 : Int)).toNat = 2 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 2 = 4 := rfl
  have hBridge12 : (2 : Rat) ^ 2 = 4 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-2 : Int) = ((1 : Rat) / (4 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS003G005082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS003G005082E2LogK]
  have hBridge16 : pow2z q11EdgeS003G005082E2LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS003G005082E2LogArgument = N3.frac (495399797692563716798052331447464429121) (2546832302238645700942492969128025000000) := rfl
  have hInt18 : (2546832302238645700942492969128025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (636708075559661425235623242282006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (495399797692563716798052331447464429121 : Int) * 4 * (636708075559661425235623242282006250000 : Int) = (495399797692563716798052331447464429121 : Int) * 2546832302238645700942492969128025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS003G005082E2LogArgument / pow2z q11EdgeS003G005082E2LogK) = N3.frac (495399797692563716798052331447464429121) (636708075559661425235623242282006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (636708075559661425235623242282006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((855490701107 : Int)-1) * 636708075559661425235623242282006250000 < (495399797692563716798052331447464429121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 465045060416664829531058509915374364895 rfl
  have hInt26 : (495399797692563716798052331447464429121 : Int) * 1099511627776 ≤ (855490701107 : Int) * 636708075559661425235623242282006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 171663015142996595704564732366631885104 rfl
  have hBridge27 : (rup (q11EdgeS003G005082E2LogArgument / pow2z q11EdgeS003G005082E2LogK)) = N3.frac (855490701107) 1099511627776 := root129_rup_cert (855490701107 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS003G005082E2LogUp = N3.frac (855490701107) (1099511627776) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (855490701107 : Int) * 1099511627776 = (855490701107 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS003G005082E2LogArgument / pow2z q11EdgeS003G005082E2LogK)) = q11EdgeS003G005082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS003G005082E2LogY_exact : logCoordinate q11EdgeS003G005082E2LogDown = q11EdgeS003G005082E2LogY := by
  have hBridge1 : q11EdgeS003G005082E2LogDown = N3.frac (427745350553) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((427745350553 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-122010463335 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G005082E2LogDown - (1 : Rat)) = N3.frac (-122010463335) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((427745350553 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (977501164441 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G005082E2LogDown + (1 : Rat)) = N3.frac (977501164441) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (977501164441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (977501164441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-122010463335 : Int) * 549755813888 * (977501164441 : Int) = (-122010463335 : Int) * 549755813888 * (977501164441 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G005082E2LogDown - (1 : Rat)) / (q11EdgeS003G005082E2LogDown + (1 : Rat))) = N3.frac (-122010463335) (977501164441) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G005082E2LogDown = ((q11EdgeS003G005082E2LogDown - (1 : Rat)) / (q11EdgeS003G005082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G005082E2LogDown = N3.frac (-122010463335) (977501164441) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G005082E2LogY = N3.frac (-122010463335) (977501164441) := rfl
  have hInt23 : (977501164441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (977501164441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-122010463335 : Int) * 977501164441 = (-122010463335 : Int) * 977501164441 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G005082E2LogDown = q11EdgeS003G005082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G005082E2LogH0 : Rat := ((61650177053051958831702241622911963843270873008613671656736683898864773842156915605317123535154365070085478889585283698652 : Rat) / 61328671816479744240293163015614065772512437820981469860678652383741484670317508423509243876036293270739622423387237202877)
def q11EdgeS003G005082E2LogH1 : Rat := ((64791070111486248217936286630772391851683325893902738938706772330326678351829860828696071387243437 : Rat) / 192552981318282619937193167201970406095890771253382424202408187355307888270972701427752189314874151)
def q11EdgeS003G005082E2LogH2 : Rat := ((67929649747157596416176569159570169113534511573988869136546791896644379232 : Rat) / 335864753307367930704102987638681824240286870997266242250690213751260696785)
def q11EdgeS003G005082E2LogH3 : Rat := ((10166209429238543640846170367295805429558633565271 : Rat) / 70300733902067152685279564139037970344584844122797)
def q11EdgeS003G005082E2LogH4 : Rat := ((10644572769787612565167316 : Rat) / 94595344121867581361405619)
def q11EdgeS003G005082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G005082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G005082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G005082E2LogP1 : Rat := ((14886553163221379322225 : Rat) / 955508526483510922842481)
def q11EdgeS003G005082E2LogP2 : Rat := ((221609465081416454668031748699658800378950625 : Rat) / 912996544182690294614020313493999614864738235361)
def q11EdgeS003G005082E2LogP3 : Rat := ((3299001083407557928937002922766698157703965015531225537519240140625 : Rat) / 872375982616540079750916851009563179844900963629262966884909646107170641)
def q11EdgeS003G005082E2LogP4 : Rat := ((49110755013671538928987175955403333592399168879551369588156833796597279237103576187890625 : Rat) / 833562689689535151243260464077793965783076931832824347196572239633367481692522517003256230800321)
def q11EdgeS003G005082E2LogP5 : Rat := ((731089865396962261745276302502218926049398007059647509381766516356297163117191148247243720660395750814931640625 : Rat) / 796476257356879795328482636566416438604057634038720387801021459529110190523604005500120050338133678840774317186847236401)
def q11EdgeS003G005082E2LogP6 : Rat := ((10883408148324240987062922827402424281542424293647075088124339039365671568734305270197181960473647124729966083090552604886269775390625 : Rat) / 761039855046173839410250476538897651668086914121900531860687754077473361712486145808323320006408455867529723458336750621080395989291718292350881)
theorem q11EdgeS003G005082E2LogH6_exact : hsum (q11EdgeS003G005082E2LogY ^ 2) 6 0 = q11EdgeS003G005082E2LogH6 := by
  have hBridge1 : q11EdgeS003G005082E2LogY = N3.frac (-122010463335) (977501164441) := rfl
  have hInt2 : (977501164441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (977501164441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (955508526483510922842481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-122010463335 : Int) * (-122010463335 : Int) * (955508526483510922842481 : Int) = (14886553163221379322225 : Int) * 977501164441 * 977501164441 := rfl
  have hBridge6 : (q11EdgeS003G005082E2LogY * q11EdgeS003G005082E2LogY) = N3.frac (14886553163221379322225) (955508526483510922842481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082E2LogY ^ 2) = (q11EdgeS003G005082E2LogY * q11EdgeS003G005082E2LogY) := pow_two q11EdgeS003G005082E2LogY
  have hBridge8 : (q11EdgeS003G005082E2LogY ^ 2) = N3.frac (14886553163221379322225) (955508526483510922842481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G005082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G005082E2LogH5_exact : hsum (q11EdgeS003G005082E2LogY ^ 2) 5 1 = q11EdgeS003G005082E2LogH5 := by
  have hBridge1 : q11EdgeS003G005082E2LogY = N3.frac (-122010463335) (977501164441) := rfl
  have hInt2 : (977501164441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (977501164441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (955508526483510922842481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-122010463335 : Int) * (-122010463335 : Int) * (955508526483510922842481 : Int) = (14886553163221379322225 : Int) * 977501164441 * 977501164441 := rfl
  have hBridge6 : (q11EdgeS003G005082E2LogY * q11EdgeS003G005082E2LogY) = N3.frac (14886553163221379322225) (955508526483510922842481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082E2LogY ^ 2) = (q11EdgeS003G005082E2LogY * q11EdgeS003G005082E2LogY) := pow_two q11EdgeS003G005082E2LogY
  have hBridge8 : (q11EdgeS003G005082E2LogY ^ 2) = N3.frac (14886553163221379322225) (955508526483510922842481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G005082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (955508526483510922842481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14886553163221379322225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 955508526483510922842481 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G005082E2LogY ^ 2) * q11EdgeS003G005082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G005082E2LogY ^ 2) * q11EdgeS003G005082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G005082E2LogY ^ 2) * q11EdgeS003G005082E2LogH6)) = q11EdgeS003G005082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G005082E2LogY ^ 2) 5 0 q11EdgeS003G005082E2LogH6 q11EdgeS003G005082E2LogH5 q11EdgeS003G005082E2LogH6_exact hBridge32
theorem q11EdgeS003G005082E2LogH4_exact : hsum (q11EdgeS003G005082E2LogY ^ 2) 4 2 = q11EdgeS003G005082E2LogH4 := by
  have hBridge1 : q11EdgeS003G005082E2LogY = N3.frac (-122010463335) (977501164441) := rfl
  have hInt2 : (977501164441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (977501164441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (955508526483510922842481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-122010463335 : Int) * (-122010463335 : Int) * (955508526483510922842481 : Int) = (14886553163221379322225 : Int) * 977501164441 * 977501164441 := rfl
  have hBridge6 : (q11EdgeS003G005082E2LogY * q11EdgeS003G005082E2LogY) = N3.frac (14886553163221379322225) (955508526483510922842481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082E2LogY ^ 2) = (q11EdgeS003G005082E2LogY * q11EdgeS003G005082E2LogY) := pow_two q11EdgeS003G005082E2LogY
  have hBridge8 : (q11EdgeS003G005082E2LogY ^ 2) = N3.frac (14886553163221379322225) (955508526483510922842481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082E2LogH4 = N3.frac (10644572769787612565167316) (94595344121867581361405619) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G005082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (955508526483510922842481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10510593791318620151267291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14886553163221379322225 : Int) * (1 : Int) * (10510593791318620151267291 : Int) = (14886553163221379322225 : Int) * 955508526483510922842481 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G005082E2LogY ^ 2) * q11EdgeS003G005082E2LogH5) = N3.frac (14886553163221379322225) (10510593791318620151267291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10510593791318620151267291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (94595344121867581361405619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10510593791318620151267291 + (14886553163221379322225 : Int) * 9) * (94595344121867581361405619 : Int) = (10644572769787612565167316 : Int) * 9 * 10510593791318620151267291 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G005082E2LogY ^ 2) * q11EdgeS003G005082E2LogH5)) = N3.frac (10644572769787612565167316) (94595344121867581361405619) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (94595344121867581361405619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (94595344121867581361405619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10644572769787612565167316 : Int) * 94595344121867581361405619 = (10644572769787612565167316 : Int) * 94595344121867581361405619 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G005082E2LogY ^ 2) * q11EdgeS003G005082E2LogH5)) = q11EdgeS003G005082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G005082E2LogY ^ 2) 4 1 q11EdgeS003G005082E2LogH5 q11EdgeS003G005082E2LogH4 q11EdgeS003G005082E2LogH5_exact hBridge32
theorem q11EdgeS003G005082E2LogH3_exact : hsum (q11EdgeS003G005082E2LogY ^ 2) 3 3 = q11EdgeS003G005082E2LogH3 := by
  have hBridge1 : q11EdgeS003G005082E2LogY = N3.frac (-122010463335) (977501164441) := rfl
  have hInt2 : (977501164441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (977501164441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (955508526483510922842481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-122010463335 : Int) * (-122010463335 : Int) * (955508526483510922842481 : Int) = (14886553163221379322225 : Int) * 977501164441 * 977501164441 := rfl
  have hBridge6 : (q11EdgeS003G005082E2LogY * q11EdgeS003G005082E2LogY) = N3.frac (14886553163221379322225) (955508526483510922842481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082E2LogY ^ 2) = (q11EdgeS003G005082E2LogY * q11EdgeS003G005082E2LogY) := pow_two q11EdgeS003G005082E2LogY
  have hBridge8 : (q11EdgeS003G005082E2LogY ^ 2) = N3.frac (14886553163221379322225) (955508526483510922842481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082E2LogH3 = N3.frac (10166209429238543640846170367295805429558633565271) (70300733902067152685279564139037970344584844122797) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G005082E2LogH4 = N3.frac (10644572769787612565167316) (94595344121867581361405619) := rfl
  have hInt19 : (955508526483510922842481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (94595344121867581361405619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10042961986009593240754223448433995763512120588971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14886553163221379322225 : Int) * (10644572769787612565167316 : Int) * (10042961986009593240754223448433995763512120588971 : Int) = (17606777604135771441706702694544238006644710900 : Int) * 955508526483510922842481 * 94595344121867581361405619 := rfl
  have hBridge23 : ((q11EdgeS003G005082E2LogY ^ 2) * q11EdgeS003G005082E2LogH4) = N3.frac (17606777604135771441706702694544238006644710900) (10042961986009593240754223448433995763512120588971) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10042961986009593240754223448433995763512120588971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (70300733902067152685279564139037970344584844122797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10042961986009593240754223448433995763512120588971 + (17606777604135771441706702694544238006644710900 : Int) * 7) * (70300733902067152685279564139037970344584844122797 : Int) = (10166209429238543640846170367295805429558633565271 : Int) * 7 * 10042961986009593240754223448433995763512120588971 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G005082E2LogY ^ 2) * q11EdgeS003G005082E2LogH4)) = N3.frac (10166209429238543640846170367295805429558633565271) (70300733902067152685279564139037970344584844122797) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (70300733902067152685279564139037970344584844122797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (70300733902067152685279564139037970344584844122797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10166209429238543640846170367295805429558633565271 : Int) * 70300733902067152685279564139037970344584844122797 = (10166209429238543640846170367295805429558633565271 : Int) * 70300733902067152685279564139037970344584844122797 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G005082E2LogY ^ 2) * q11EdgeS003G005082E2LogH4)) = q11EdgeS003G005082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G005082E2LogY ^ 2) 3 2 q11EdgeS003G005082E2LogH4 q11EdgeS003G005082E2LogH3 q11EdgeS003G005082E2LogH4_exact hBridge32
theorem q11EdgeS003G005082E2LogH2_exact : hsum (q11EdgeS003G005082E2LogY ^ 2) 2 4 = q11EdgeS003G005082E2LogH2 := by
  have hBridge1 : q11EdgeS003G005082E2LogY = N3.frac (-122010463335) (977501164441) := rfl
  have hInt2 : (977501164441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (977501164441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (955508526483510922842481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-122010463335 : Int) * (-122010463335 : Int) * (955508526483510922842481 : Int) = (14886553163221379322225 : Int) * 977501164441 * 977501164441 := rfl
  have hBridge6 : (q11EdgeS003G005082E2LogY * q11EdgeS003G005082E2LogY) = N3.frac (14886553163221379322225) (955508526483510922842481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082E2LogY ^ 2) = (q11EdgeS003G005082E2LogY * q11EdgeS003G005082E2LogY) := pow_two q11EdgeS003G005082E2LogY
  have hBridge8 : (q11EdgeS003G005082E2LogY ^ 2) = N3.frac (14886553163221379322225) (955508526483510922842481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082E2LogH2 = N3.frac (67929649747157596416176569159570169113534511573988869136546791896644379232) (335864753307367930704102987638681824240286870997266242250690213751260696785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G005082E2LogH3 = N3.frac (10166209429238543640846170367295805429558633565271) (70300733902067152685279564139037970344584844122797) := rfl
  have hInt19 : (955508526483510922842481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (70300733902067152685279564139037970344584844122797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (67172950661473586140820597527736364848057374199453248450138042750252139357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14886553163221379322225 : Int) * (10166209429238543640846170367295805429558633565271 : Int) * (67172950661473586140820597527736364848057374199453248450138042750252139357 : Int) = (151339817136802055071194326366760853095427474907124137281749829278447975 : Int) * 955508526483510922842481 * 70300733902067152685279564139037970344584844122797 := rfl
  have hBridge23 : ((q11EdgeS003G005082E2LogY ^ 2) * q11EdgeS003G005082E2LogH3) = N3.frac (151339817136802055071194326366760853095427474907124137281749829278447975) (67172950661473586140820597527736364848057374199453248450138042750252139357) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (67172950661473586140820597527736364848057374199453248450138042750252139357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (335864753307367930704102987638681824240286870997266242250690213751260696785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 67172950661473586140820597527736364848057374199453248450138042750252139357 + (151339817136802055071194326366760853095427474907124137281749829278447975 : Int) * 5) * (335864753307367930704102987638681824240286870997266242250690213751260696785 : Int) = (67929649747157596416176569159570169113534511573988869136546791896644379232 : Int) * 5 * 67172950661473586140820597527736364848057374199453248450138042750252139357 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G005082E2LogY ^ 2) * q11EdgeS003G005082E2LogH3)) = N3.frac (67929649747157596416176569159570169113534511573988869136546791896644379232) (335864753307367930704102987638681824240286870997266242250690213751260696785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (335864753307367930704102987638681824240286870997266242250690213751260696785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (335864753307367930704102987638681824240286870997266242250690213751260696785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (67929649747157596416176569159570169113534511573988869136546791896644379232 : Int) * 335864753307367930704102987638681824240286870997266242250690213751260696785 = (67929649747157596416176569159570169113534511573988869136546791896644379232 : Int) * 335864753307367930704102987638681824240286870997266242250690213751260696785 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G005082E2LogY ^ 2) * q11EdgeS003G005082E2LogH3)) = q11EdgeS003G005082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G005082E2LogY ^ 2) 2 3 q11EdgeS003G005082E2LogH3 q11EdgeS003G005082E2LogH2 q11EdgeS003G005082E2LogH3_exact hBridge32
theorem q11EdgeS003G005082E2LogH1_exact : hsum (q11EdgeS003G005082E2LogY ^ 2) 1 5 = q11EdgeS003G005082E2LogH1 := by
  have hBridge1 : q11EdgeS003G005082E2LogY = N3.frac (-122010463335) (977501164441) := rfl
  have hInt2 : (977501164441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (977501164441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (955508526483510922842481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-122010463335 : Int) * (-122010463335 : Int) * (955508526483510922842481 : Int) = (14886553163221379322225 : Int) * 977501164441 * 977501164441 := rfl
  have hBridge6 : (q11EdgeS003G005082E2LogY * q11EdgeS003G005082E2LogY) = N3.frac (14886553163221379322225) (955508526483510922842481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082E2LogY ^ 2) = (q11EdgeS003G005082E2LogY * q11EdgeS003G005082E2LogY) := pow_two q11EdgeS003G005082E2LogY
  have hBridge8 : (q11EdgeS003G005082E2LogY ^ 2) = N3.frac (14886553163221379322225) (955508526483510922842481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082E2LogH1 = N3.frac (64791070111486248217936286630772391851683325893902738938706772330326678351829860828696071387243437) (192552981318282619937193167201970406095890771253382424202408187355307888270972701427752189314874151) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G005082E2LogH2 = N3.frac (67929649747157596416176569159570169113534511573988869136546791896644379232) (335864753307367930704102987638681824240286870997266242250690213751260696785) := rfl
  have hInt19 : (955508526483510922842481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (335864753307367930704102987638681824240286870997266242250690213751260696785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (64184327106094206645731055733990135365296923751127474734136062451769296090324233809250729771624717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14886553163221379322225 : Int) * (67929649747157596416176569159570169113534511573988869136546791896644379232 : Int) * (64184327106094206645731055733990135365296923751127474734136062451769296090324233809250729771624717 : Int) = (202247668464013857401743632260752162128800714258421401523569959519127420501875673148447205206240 : Int) * 955508526483510922842481 * 335864753307367930704102987638681824240286870997266242250690213751260696785 := rfl
  have hBridge23 : ((q11EdgeS003G005082E2LogY ^ 2) * q11EdgeS003G005082E2LogH2) = N3.frac (202247668464013857401743632260752162128800714258421401523569959519127420501875673148447205206240) (64184327106094206645731055733990135365296923751127474734136062451769296090324233809250729771624717) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (64184327106094206645731055733990135365296923751127474734136062451769296090324233809250729771624717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (192552981318282619937193167201970406095890771253382424202408187355307888270972701427752189314874151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 64184327106094206645731055733990135365296923751127474734136062451769296090324233809250729771624717 + (202247668464013857401743632260752162128800714258421401523569959519127420501875673148447205206240 : Int) * 3) * (192552981318282619937193167201970406095890771253382424202408187355307888270972701427752189314874151 : Int) = (64791070111486248217936286630772391851683325893902738938706772330326678351829860828696071387243437 : Int) * 3 * 64184327106094206645731055733990135365296923751127474734136062451769296090324233809250729771624717 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G005082E2LogY ^ 2) * q11EdgeS003G005082E2LogH2)) = N3.frac (64791070111486248217936286630772391851683325893902738938706772330326678351829860828696071387243437) (192552981318282619937193167201970406095890771253382424202408187355307888270972701427752189314874151) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (192552981318282619937193167201970406095890771253382424202408187355307888270972701427752189314874151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (192552981318282619937193167201970406095890771253382424202408187355307888270972701427752189314874151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (64791070111486248217936286630772391851683325893902738938706772330326678351829860828696071387243437 : Int) * 192552981318282619937193167201970406095890771253382424202408187355307888270972701427752189314874151 = (64791070111486248217936286630772391851683325893902738938706772330326678351829860828696071387243437 : Int) * 192552981318282619937193167201970406095890771253382424202408187355307888270972701427752189314874151 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G005082E2LogY ^ 2) * q11EdgeS003G005082E2LogH2)) = q11EdgeS003G005082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G005082E2LogY ^ 2) 1 4 q11EdgeS003G005082E2LogH2 q11EdgeS003G005082E2LogH1 q11EdgeS003G005082E2LogH2_exact hBridge32
theorem q11EdgeS003G005082E2LogH0_exact : hsum (q11EdgeS003G005082E2LogY ^ 2) 0 6 = q11EdgeS003G005082E2LogH0 := by
  have hBridge1 : q11EdgeS003G005082E2LogY = N3.frac (-122010463335) (977501164441) := rfl
  have hInt2 : (977501164441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (977501164441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (955508526483510922842481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-122010463335 : Int) * (-122010463335 : Int) * (955508526483510922842481 : Int) = (14886553163221379322225 : Int) * 977501164441 * 977501164441 := rfl
  have hBridge6 : (q11EdgeS003G005082E2LogY * q11EdgeS003G005082E2LogY) = N3.frac (14886553163221379322225) (955508526483510922842481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082E2LogY ^ 2) = (q11EdgeS003G005082E2LogY * q11EdgeS003G005082E2LogY) := pow_two q11EdgeS003G005082E2LogY
  have hBridge8 : (q11EdgeS003G005082E2LogY ^ 2) = N3.frac (14886553163221379322225) (955508526483510922842481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082E2LogH0 = N3.frac (61650177053051958831702241622911963843270873008613671656736683898864773842156915605317123535154365070085478889585283698652) (61328671816479744240293163015614065772512437820981469860678652383741484670317508423509243876036293270739622423387237202877) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G005082E2LogH1 = N3.frac (64791070111486248217936286630772391851683325893902738938706772330326678351829860828696071387243437) (192552981318282619937193167201970406095890771253382424202408187355307888270972701427752189314874151) := rfl
  have hInt19 : (955508526483510922842481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (192552981318282619937193167201970406095890771253382424202408187355307888270972701427752189314874151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (61328671816479744240293163015614065772512437820981469860678652383741484670317508423509243876036293270739622423387237202877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14886553163221379322225 : Int) * (64791070111486248217936286630772391851683325893902738938706772330326678351829860828696071387243437 : Int) * (61328671816479744240293163015614065772512437820981469860678652383741484670317508423509243876036293270739622423387237202877 : Int) = (321505236572214591409078607297898070758435187632201796058031515123289171839407181807879659118071799345856466198046495775 : Int) * 955508526483510922842481 * 192552981318282619937193167201970406095890771253382424202408187355307888270972701427752189314874151 := rfl
  have hBridge23 : ((q11EdgeS003G005082E2LogY ^ 2) * q11EdgeS003G005082E2LogH1) = N3.frac (321505236572214591409078607297898070758435187632201796058031515123289171839407181807879659118071799345856466198046495775) (61328671816479744240293163015614065772512437820981469860678652383741484670317508423509243876036293270739622423387237202877) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (61328671816479744240293163015614065772512437820981469860678652383741484670317508423509243876036293270739622423387237202877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (61328671816479744240293163015614065772512437820981469860678652383741484670317508423509243876036293270739622423387237202877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 61328671816479744240293163015614065772512437820981469860678652383741484670317508423509243876036293270739622423387237202877 + (321505236572214591409078607297898070758435187632201796058031515123289171839407181807879659118071799345856466198046495775 : Int) * 1) * (61328671816479744240293163015614065772512437820981469860678652383741484670317508423509243876036293270739622423387237202877 : Int) = (61650177053051958831702241622911963843270873008613671656736683898864773842156915605317123535154365070085478889585283698652 : Int) * 1 * 61328671816479744240293163015614065772512437820981469860678652383741484670317508423509243876036293270739622423387237202877 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G005082E2LogY ^ 2) * q11EdgeS003G005082E2LogH1)) = N3.frac (61650177053051958831702241622911963843270873008613671656736683898864773842156915605317123535154365070085478889585283698652) (61328671816479744240293163015614065772512437820981469860678652383741484670317508423509243876036293270739622423387237202877) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (61328671816479744240293163015614065772512437820981469860678652383741484670317508423509243876036293270739622423387237202877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (61328671816479744240293163015614065772512437820981469860678652383741484670317508423509243876036293270739622423387237202877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (61650177053051958831702241622911963843270873008613671656736683898864773842156915605317123535154365070085478889585283698652 : Int) * 61328671816479744240293163015614065772512437820981469860678652383741484670317508423509243876036293270739622423387237202877 = (61650177053051958831702241622911963843270873008613671656736683898864773842156915605317123535154365070085478889585283698652 : Int) * 61328671816479744240293163015614065772512437820981469860678652383741484670317508423509243876036293270739622423387237202877 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G005082E2LogY ^ 2) * q11EdgeS003G005082E2LogH1)) = q11EdgeS003G005082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G005082E2LogY ^ 2) 0 5 q11EdgeS003G005082E2LogH1 q11EdgeS003G005082E2LogH0 q11EdgeS003G005082E2LogH1_exact hBridge32
theorem q11EdgeS003G005082E2LogP0_exact : (q11EdgeS003G005082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G005082E2LogP0 := by
  have hBridge1 : q11EdgeS003G005082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G005082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G005082E2LogP1_exact : (q11EdgeS003G005082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G005082E2LogP1 := by
  have hBridge1 : q11EdgeS003G005082E2LogP1 = N3.frac (14886553163221379322225) (955508526483510922842481) := rfl
  have hBridge2 : q11EdgeS003G005082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G005082E2LogY = N3.frac (-122010463335) (977501164441) := rfl
  have hInt4 : (977501164441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (977501164441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (955508526483510922842481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-122010463335 : Int) * (-122010463335 : Int) * (955508526483510922842481 : Int) = (14886553163221379322225 : Int) * 977501164441 * 977501164441 := rfl
  have hBridge8 : (q11EdgeS003G005082E2LogY * q11EdgeS003G005082E2LogY) = N3.frac (14886553163221379322225) (955508526483510922842481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082E2LogY ^ 2) = (q11EdgeS003G005082E2LogY * q11EdgeS003G005082E2LogY) := pow_two q11EdgeS003G005082E2LogY
  have hBridge10 : (q11EdgeS003G005082E2LogY ^ 2) = N3.frac (14886553163221379322225) (955508526483510922842481) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (955508526483510922842481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (955508526483510922842481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (14886553163221379322225 : Int) * (955508526483510922842481 : Int) = (14886553163221379322225 : Int) * 1 * 955508526483510922842481 := rfl
  have hBridge15 : (q11EdgeS003G005082E2LogP0 * (q11EdgeS003G005082E2LogY ^ 2)) = N3.frac (14886553163221379322225) (955508526483510922842481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (955508526483510922842481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (955508526483510922842481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14886553163221379322225 : Int) * 955508526483510922842481 = (14886553163221379322225 : Int) * 955508526483510922842481 := rfl
  have hBridge19 : (q11EdgeS003G005082E2LogP0 * (q11EdgeS003G005082E2LogY ^ 2)) = q11EdgeS003G005082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082E2LogY ^ 2) 0 q11EdgeS003G005082E2LogP0 q11EdgeS003G005082E2LogP1 q11EdgeS003G005082E2LogP0_exact hBridge19
theorem q11EdgeS003G005082E2LogP2_exact : (q11EdgeS003G005082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G005082E2LogP2 := by
  have hBridge1 : q11EdgeS003G005082E2LogP2 = N3.frac (221609465081416454668031748699658800378950625) (912996544182690294614020313493999614864738235361) := rfl
  have hBridge2 : q11EdgeS003G005082E2LogP1 = N3.frac (14886553163221379322225) (955508526483510922842481) := rfl
  have hBridge3 : q11EdgeS003G005082E2LogY = N3.frac (-122010463335) (977501164441) := rfl
  have hInt4 : (977501164441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (977501164441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (955508526483510922842481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-122010463335 : Int) * (-122010463335 : Int) * (955508526483510922842481 : Int) = (14886553163221379322225 : Int) * 977501164441 * 977501164441 := rfl
  have hBridge8 : (q11EdgeS003G005082E2LogY * q11EdgeS003G005082E2LogY) = N3.frac (14886553163221379322225) (955508526483510922842481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082E2LogY ^ 2) = (q11EdgeS003G005082E2LogY * q11EdgeS003G005082E2LogY) := pow_two q11EdgeS003G005082E2LogY
  have hBridge10 : (q11EdgeS003G005082E2LogY ^ 2) = N3.frac (14886553163221379322225) (955508526483510922842481) := hBridge9.trans hBridge8
  have hInt11 : (955508526483510922842481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (955508526483510922842481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (912996544182690294614020313493999614864738235361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14886553163221379322225 : Int) * (14886553163221379322225 : Int) * (912996544182690294614020313493999614864738235361 : Int) = (221609465081416454668031748699658800378950625 : Int) * 955508526483510922842481 * 955508526483510922842481 := rfl
  have hBridge15 : (q11EdgeS003G005082E2LogP1 * (q11EdgeS003G005082E2LogY ^ 2)) = N3.frac (221609465081416454668031748699658800378950625) (912996544182690294614020313493999614864738235361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (912996544182690294614020313493999614864738235361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (912996544182690294614020313493999614864738235361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (221609465081416454668031748699658800378950625 : Int) * 912996544182690294614020313493999614864738235361 = (221609465081416454668031748699658800378950625 : Int) * 912996544182690294614020313493999614864738235361 := rfl
  have hBridge19 : (q11EdgeS003G005082E2LogP1 * (q11EdgeS003G005082E2LogY ^ 2)) = q11EdgeS003G005082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082E2LogY ^ 2) 1 q11EdgeS003G005082E2LogP1 q11EdgeS003G005082E2LogP2 q11EdgeS003G005082E2LogP1_exact hBridge19
theorem q11EdgeS003G005082E2LogP3_exact : (q11EdgeS003G005082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G005082E2LogP3 := by
  have hBridge1 : q11EdgeS003G005082E2LogP3 = N3.frac (3299001083407557928937002922766698157703965015531225537519240140625) (872375982616540079750916851009563179844900963629262966884909646107170641) := rfl
  have hBridge2 : q11EdgeS003G005082E2LogP2 = N3.frac (221609465081416454668031748699658800378950625) (912996544182690294614020313493999614864738235361) := rfl
  have hBridge3 : q11EdgeS003G005082E2LogY = N3.frac (-122010463335) (977501164441) := rfl
  have hInt4 : (977501164441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (977501164441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (955508526483510922842481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-122010463335 : Int) * (-122010463335 : Int) * (955508526483510922842481 : Int) = (14886553163221379322225 : Int) * 977501164441 * 977501164441 := rfl
  have hBridge8 : (q11EdgeS003G005082E2LogY * q11EdgeS003G005082E2LogY) = N3.frac (14886553163221379322225) (955508526483510922842481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082E2LogY ^ 2) = (q11EdgeS003G005082E2LogY * q11EdgeS003G005082E2LogY) := pow_two q11EdgeS003G005082E2LogY
  have hBridge10 : (q11EdgeS003G005082E2LogY ^ 2) = N3.frac (14886553163221379322225) (955508526483510922842481) := hBridge9.trans hBridge8
  have hInt11 : (912996544182690294614020313493999614864738235361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (955508526483510922842481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (872375982616540079750916851009563179844900963629262966884909646107170641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (221609465081416454668031748699658800378950625 : Int) * (14886553163221379322225 : Int) * (872375982616540079750916851009563179844900963629262966884909646107170641 : Int) = (3299001083407557928937002922766698157703965015531225537519240140625 : Int) * 912996544182690294614020313493999614864738235361 * 955508526483510922842481 := rfl
  have hBridge15 : (q11EdgeS003G005082E2LogP2 * (q11EdgeS003G005082E2LogY ^ 2)) = N3.frac (3299001083407557928937002922766698157703965015531225537519240140625) (872375982616540079750916851009563179844900963629262966884909646107170641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (872375982616540079750916851009563179844900963629262966884909646107170641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (872375982616540079750916851009563179844900963629262966884909646107170641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3299001083407557928937002922766698157703965015531225537519240140625 : Int) * 872375982616540079750916851009563179844900963629262966884909646107170641 = (3299001083407557928937002922766698157703965015531225537519240140625 : Int) * 872375982616540079750916851009563179844900963629262966884909646107170641 := rfl
  have hBridge19 : (q11EdgeS003G005082E2LogP2 * (q11EdgeS003G005082E2LogY ^ 2)) = q11EdgeS003G005082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082E2LogY ^ 2) 2 q11EdgeS003G005082E2LogP2 q11EdgeS003G005082E2LogP3 q11EdgeS003G005082E2LogP2_exact hBridge19
theorem q11EdgeS003G005082E2LogP4_exact : (q11EdgeS003G005082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G005082E2LogP4 := by
  have hBridge1 : q11EdgeS003G005082E2LogP4 = N3.frac (49110755013671538928987175955403333592399168879551369588156833796597279237103576187890625) (833562689689535151243260464077793965783076931832824347196572239633367481692522517003256230800321) := rfl
  have hBridge2 : q11EdgeS003G005082E2LogP3 = N3.frac (3299001083407557928937002922766698157703965015531225537519240140625) (872375982616540079750916851009563179844900963629262966884909646107170641) := rfl
  have hBridge3 : q11EdgeS003G005082E2LogY = N3.frac (-122010463335) (977501164441) := rfl
  have hInt4 : (977501164441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (977501164441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (955508526483510922842481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-122010463335 : Int) * (-122010463335 : Int) * (955508526483510922842481 : Int) = (14886553163221379322225 : Int) * 977501164441 * 977501164441 := rfl
  have hBridge8 : (q11EdgeS003G005082E2LogY * q11EdgeS003G005082E2LogY) = N3.frac (14886553163221379322225) (955508526483510922842481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082E2LogY ^ 2) = (q11EdgeS003G005082E2LogY * q11EdgeS003G005082E2LogY) := pow_two q11EdgeS003G005082E2LogY
  have hBridge10 : (q11EdgeS003G005082E2LogY ^ 2) = N3.frac (14886553163221379322225) (955508526483510922842481) := hBridge9.trans hBridge8
  have hInt11 : (872375982616540079750916851009563179844900963629262966884909646107170641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (955508526483510922842481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (833562689689535151243260464077793965783076931832824347196572239633367481692522517003256230800321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3299001083407557928937002922766698157703965015531225537519240140625 : Int) * (14886553163221379322225 : Int) * (833562689689535151243260464077793965783076931832824347196572239633367481692522517003256230800321 : Int) = (49110755013671538928987175955403333592399168879551369588156833796597279237103576187890625 : Int) * 872375982616540079750916851009563179844900963629262966884909646107170641 * 955508526483510922842481 := rfl
  have hBridge15 : (q11EdgeS003G005082E2LogP3 * (q11EdgeS003G005082E2LogY ^ 2)) = N3.frac (49110755013671538928987175955403333592399168879551369588156833796597279237103576187890625) (833562689689535151243260464077793965783076931832824347196572239633367481692522517003256230800321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (833562689689535151243260464077793965783076931832824347196572239633367481692522517003256230800321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (833562689689535151243260464077793965783076931832824347196572239633367481692522517003256230800321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (49110755013671538928987175955403333592399168879551369588156833796597279237103576187890625 : Int) * 833562689689535151243260464077793965783076931832824347196572239633367481692522517003256230800321 = (49110755013671538928987175955403333592399168879551369588156833796597279237103576187890625 : Int) * 833562689689535151243260464077793965783076931832824347196572239633367481692522517003256230800321 := rfl
  have hBridge19 : (q11EdgeS003G005082E2LogP3 * (q11EdgeS003G005082E2LogY ^ 2)) = q11EdgeS003G005082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082E2LogY ^ 2) 3 q11EdgeS003G005082E2LogP3 q11EdgeS003G005082E2LogP4 q11EdgeS003G005082E2LogP3_exact hBridge19
theorem q11EdgeS003G005082E2LogP5_exact : (q11EdgeS003G005082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G005082E2LogP5 := by
  have hBridge1 : q11EdgeS003G005082E2LogP5 = N3.frac (731089865396962261745276302502218926049398007059647509381766516356297163117191148247243720660395750814931640625) (796476257356879795328482636566416438604057634038720387801021459529110190523604005500120050338133678840774317186847236401) := rfl
  have hBridge2 : q11EdgeS003G005082E2LogP4 = N3.frac (49110755013671538928987175955403333592399168879551369588156833796597279237103576187890625) (833562689689535151243260464077793965783076931832824347196572239633367481692522517003256230800321) := rfl
  have hBridge3 : q11EdgeS003G005082E2LogY = N3.frac (-122010463335) (977501164441) := rfl
  have hInt4 : (977501164441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (977501164441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (955508526483510922842481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-122010463335 : Int) * (-122010463335 : Int) * (955508526483510922842481 : Int) = (14886553163221379322225 : Int) * 977501164441 * 977501164441 := rfl
  have hBridge8 : (q11EdgeS003G005082E2LogY * q11EdgeS003G005082E2LogY) = N3.frac (14886553163221379322225) (955508526483510922842481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082E2LogY ^ 2) = (q11EdgeS003G005082E2LogY * q11EdgeS003G005082E2LogY) := pow_two q11EdgeS003G005082E2LogY
  have hBridge10 : (q11EdgeS003G005082E2LogY ^ 2) = N3.frac (14886553163221379322225) (955508526483510922842481) := hBridge9.trans hBridge8
  have hInt11 : (833562689689535151243260464077793965783076931832824347196572239633367481692522517003256230800321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (955508526483510922842481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (796476257356879795328482636566416438604057634038720387801021459529110190523604005500120050338133678840774317186847236401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49110755013671538928987175955403333592399168879551369588156833796597279237103576187890625 : Int) * (14886553163221379322225 : Int) * (796476257356879795328482636566416438604057634038720387801021459529110190523604005500120050338133678840774317186847236401 : Int) = (731089865396962261745276302502218926049398007059647509381766516356297163117191148247243720660395750814931640625 : Int) * 833562689689535151243260464077793965783076931832824347196572239633367481692522517003256230800321 * 955508526483510922842481 := rfl
  have hBridge15 : (q11EdgeS003G005082E2LogP4 * (q11EdgeS003G005082E2LogY ^ 2)) = N3.frac (731089865396962261745276302502218926049398007059647509381766516356297163117191148247243720660395750814931640625) (796476257356879795328482636566416438604057634038720387801021459529110190523604005500120050338133678840774317186847236401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (796476257356879795328482636566416438604057634038720387801021459529110190523604005500120050338133678840774317186847236401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (796476257356879795328482636566416438604057634038720387801021459529110190523604005500120050338133678840774317186847236401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (731089865396962261745276302502218926049398007059647509381766516356297163117191148247243720660395750814931640625 : Int) * 796476257356879795328482636566416438604057634038720387801021459529110190523604005500120050338133678840774317186847236401 = (731089865396962261745276302502218926049398007059647509381766516356297163117191148247243720660395750814931640625 : Int) * 796476257356879795328482636566416438604057634038720387801021459529110190523604005500120050338133678840774317186847236401 := rfl
  have hBridge19 : (q11EdgeS003G005082E2LogP4 * (q11EdgeS003G005082E2LogY ^ 2)) = q11EdgeS003G005082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082E2LogY ^ 2) 4 q11EdgeS003G005082E2LogP4 q11EdgeS003G005082E2LogP5 q11EdgeS003G005082E2LogP4_exact hBridge19
theorem q11EdgeS003G005082E2LogP6_exact : (q11EdgeS003G005082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G005082E2LogP6 := by
  have hBridge1 : q11EdgeS003G005082E2LogP6 = N3.frac (10883408148324240987062922827402424281542424293647075088124339039365671568734305270197181960473647124729966083090552604886269775390625) (761039855046173839410250476538897651668086914121900531860687754077473361712486145808323320006408455867529723458336750621080395989291718292350881) := rfl
  have hBridge2 : q11EdgeS003G005082E2LogP5 = N3.frac (731089865396962261745276302502218926049398007059647509381766516356297163117191148247243720660395750814931640625) (796476257356879795328482636566416438604057634038720387801021459529110190523604005500120050338133678840774317186847236401) := rfl
  have hBridge3 : q11EdgeS003G005082E2LogY = N3.frac (-122010463335) (977501164441) := rfl
  have hInt4 : (977501164441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (977501164441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (955508526483510922842481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-122010463335 : Int) * (-122010463335 : Int) * (955508526483510922842481 : Int) = (14886553163221379322225 : Int) * 977501164441 * 977501164441 := rfl
  have hBridge8 : (q11EdgeS003G005082E2LogY * q11EdgeS003G005082E2LogY) = N3.frac (14886553163221379322225) (955508526483510922842481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082E2LogY ^ 2) = (q11EdgeS003G005082E2LogY * q11EdgeS003G005082E2LogY) := pow_two q11EdgeS003G005082E2LogY
  have hBridge10 : (q11EdgeS003G005082E2LogY ^ 2) = N3.frac (14886553163221379322225) (955508526483510922842481) := hBridge9.trans hBridge8
  have hInt11 : (796476257356879795328482636566416438604057634038720387801021459529110190523604005500120050338133678840774317186847236401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (955508526483510922842481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (761039855046173839410250476538897651668086914121900531860687754077473361712486145808323320006408455867529723458336750621080395989291718292350881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (731089865396962261745276302502218926049398007059647509381766516356297163117191148247243720660395750814931640625 : Int) * (14886553163221379322225 : Int) * (761039855046173839410250476538897651668086914121900531860687754077473361712486145808323320006408455867529723458336750621080395989291718292350881 : Int) = (10883408148324240987062922827402424281542424293647075088124339039365671568734305270197181960473647124729966083090552604886269775390625 : Int) * 796476257356879795328482636566416438604057634038720387801021459529110190523604005500120050338133678840774317186847236401 * 955508526483510922842481 := rfl
  have hBridge15 : (q11EdgeS003G005082E2LogP5 * (q11EdgeS003G005082E2LogY ^ 2)) = N3.frac (10883408148324240987062922827402424281542424293647075088124339039365671568734305270197181960473647124729966083090552604886269775390625) (761039855046173839410250476538897651668086914121900531860687754077473361712486145808323320006408455867529723458336750621080395989291718292350881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (761039855046173839410250476538897651668086914121900531860687754077473361712486145808323320006408455867529723458336750621080395989291718292350881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (761039855046173839410250476538897651668086914121900531860687754077473361712486145808323320006408455867529723458336750621080395989291718292350881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10883408148324240987062922827402424281542424293647075088124339039365671568734305270197181960473647124729966083090552604886269775390625 : Int) * 761039855046173839410250476538897651668086914121900531860687754077473361712486145808323320006408455867529723458336750621080395989291718292350881 = (10883408148324240987062922827402424281542424293647075088124339039365671568734305270197181960473647124729966083090552604886269775390625 : Int) * 761039855046173839410250476538897651668086914121900531860687754077473361712486145808323320006408455867529723458336750621080395989291718292350881 := rfl
  have hBridge19 : (q11EdgeS003G005082E2LogP5 * (q11EdgeS003G005082E2LogY ^ 2)) = q11EdgeS003G005082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082E2LogY ^ 2) 5 q11EdgeS003G005082E2LogP5 q11EdgeS003G005082E2LogP6 q11EdgeS003G005082E2LogP5_exact hBridge19
def q11EdgeS003G005082E2LogPositive : QI := ⟨((-900082496167 : Rat) / 549755813888), ((-450041248081 : Rat) / 274877906944)⟩
theorem q11EdgeS003G005082E2LogPositive_exact : logPos q11EdgeS003G005082E2LogArgument q11EdgeS003G005082E2LogK = q11EdgeS003G005082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G005082E2LogArgument q11EdgeS003G005082E2LogK q11EdgeS003G005082E2LogDown q11EdgeS003G005082E2LogUp q11EdgeS003G005082E2LogY q11EdgeS003G005082E2LogH0 q11EdgeS003G005082E2LogP6 q11EdgeS003G005082E2LogPositive
    q11EdgeS003G005082E2LogDown_exact q11EdgeS003G005082E2LogUp_exact q11EdgeS003G005082E2LogY_exact q11EdgeS003G005082E2LogH0_exact q11EdgeS003G005082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G005082E2LogDown = N3.frac (427745350553) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G005082E2LogUp = N3.frac (855490701107) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G005082E2LogY = N3.frac (-122010463335) (977501164441) := rfl
  have hBridge7 : q11EdgeS003G005082E2LogH0 = N3.frac (61650177053051958831702241622911963843270873008613671656736683898864773842156915605317123535154365070085478889585283698652) (61328671816479744240293163015614065772512437820981469860678652383741484670317508423509243876036293270739622423387237202877) := rfl
  have hBridge8 : q11EdgeS003G005082E2LogP6 = N3.frac (10883408148324240987062922827402424281542424293647075088124339039365671568734305270197181960473647124729966083090552604886269775390625) (761039855046173839410250476538897651668086914121900531860687754077473361712486145808323320006408455867529723458336750621080395989291718292350881) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (427745350553 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 427745350552 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G005082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (977501164441 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 977501164440 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-122010463335 : Int) * 1 < (0 : Int) * 977501164441 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122010463334 rfl
  have hBridge16 : q11EdgeS003G005082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G005082E2LogY) = N3.frac (122010463335) (977501164441) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-122010463335) (977501164441))
  have hInt18 : (977501164441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (61328671816479744240293163015614065772512437820981469860678652383741484670317508423509243876036293270739622423387237202877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (59948848114228888648376429758973784357289270180164995490297128743617961641553515473170112068352924927725353392177698677270143255296757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-122010463335 : Int) * (61650177053051958831702241622911963843270873008613671656736683898864773842156915605317123535154365070085478889585283698652 : Int) * (59948848114228888648376429758973784357289270180164995490297128743617961641553515473170112068352924927725353392177698677270143255296757 : Int) = (-7521966666927654372885335787169611060432246537690899524853999876591925336991553428779234232133617242948869027373661770069953034924420 : Int) * 977501164441 * 61328671816479744240293163015614065772512437820981469860678652383741484670317508423509243876036293270739622423387237202877 := rfl
  have hBridge22 : (q11EdgeS003G005082E2LogY * q11EdgeS003G005082E2LogH0) = N3.frac (-7521966666927654372885335787169611060432246537690899524853999876591925336991553428779234232133617242948869027373661770069953034924420) (59948848114228888648376429758973784357289270180164995490297128743617961641553515473170112068352924927725353392177698677270143255296757) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (59948848114228888648376429758973784357289270180164995490297128743617961641553515473170112068352924927725353392177698677270143255296757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (59948848114228888648376429758973784357289270180164995490297128743617961641553515473170112068352924927725353392177698677270143255296757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-7521966666927654372885335787169611060432246537690899524853999876591925336991553428779234232133617242948869027373661770069953034924420 : Int) * (59948848114228888648376429758973784357289270180164995490297128743617961641553515473170112068352924927725353392177698677270143255296757 : Int) = (-15043933333855308745770671574339222120864493075381799049707999753183850673983106857558468464267234485897738054747323540139906069848840 : Int) * 1 * 59948848114228888648376429758973784357289270180164995490297128743617961641553515473170112068352924927725353392177698677270143255296757 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G005082E2LogY * q11EdgeS003G005082E2LogH0)) = N3.frac (-15043933333855308745770671574339222120864493075381799049707999753183850673983106857558468464267234485897738054747323540139906069848840) (59948848114228888648376429758973784357289270180164995490297128743617961641553515473170112068352924927725353392177698677270143255296757) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (977501164441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (761039855046173839410250476538897651668086914121900531860687754077473361712486145808323320006408455867529723458336750621080395989291718292350881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (743917344493644777845231577528247605936075364592952136913799500001839256801113993376716156496079337192779063522702887281210317041010040797610726240852222521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (122010463335 : Int) * (10883408148324240987062922827402424281542424293647075088124339039365671568734305270197181960473647124729966083090552604886269775390625 : Int) * (743917344493644777845231577528247605936075364592952136913799500001839256801113993376716156496079337192779063522702887281210317041010040797610726240852222521 : Int) = (1327889670840955046643744954970718021093245676527039728469586562283634392594708885526090537808693341745593698556713432083364960275216536865234375 : Int) * 977501164441 * 761039855046173839410250476538897651668086914121900531860687754077473361712486145808323320006408455867529723458336750621080395989291718292350881 := rfl
  have hBridge32 : ((-q11EdgeS003G005082E2LogY) * q11EdgeS003G005082E2LogP6) = N3.frac (1327889670840955046643744954970718021093245676527039728469586562283634392594708885526090537808693341745593698556713432083364960275216536865234375) (743917344493644777845231577528247605936075364592952136913799500001839256801113993376716156496079337192779063522702887281210317041010040797610726240852222521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (977501164441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (977501164441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (955508526483510922842481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-122010463335 : Int) * (-122010463335 : Int) * (955508526483510922842481 : Int) = (14886553163221379322225 : Int) * 977501164441 * 977501164441 := rfl
  have hBridge37 : (q11EdgeS003G005082E2LogY * q11EdgeS003G005082E2LogY) = N3.frac (14886553163221379322225) (955508526483510922842481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G005082E2LogY ^ 2) = (q11EdgeS003G005082E2LogY * q11EdgeS003G005082E2LogY) := pow_two q11EdgeS003G005082E2LogY
  have hBridge39 : (q11EdgeS003G005082E2LogY ^ 2) = N3.frac (14886553163221379322225) (955508526483510922842481) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (955508526483510922842481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (955508526483510922842481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 955508526483510922842481 - (14886553163221379322225 : Int) * 1) * (955508526483510922842481 : Int) = (940621973320289543520256 : Int) * 1 * 955508526483510922842481 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G005082E2LogY ^ 2)) = N3.frac (940621973320289543520256) (955508526483510922842481) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (743917344493644777845231577528247605936075364592952136913799500001839256801113993376716156496079337192779063522702887281210317041010040797610726240852222521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (955508526483510922842481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (732327322227068776767593130827071098305883267922834516143036989767443979621064553530697544299979075421805678206752084092287126510717373294375938679736631296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (940621973320289543520256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1327889670840955046643744954970718021093245676527039728469586562283634392594708885526090537808693341745593698556713432083364960275216536865234375 : Int) * 955508526483510922842481 * (732327322227068776767593130827071098305883267922834516143036989767443979621064553530697544299979075421805678206752084092287126510717373294375938679736631296 : Int) = (1327889670840955046643744954970718021093245676527039728469586562283634392594708885526090537808693341745593698556713432083364960275216536865234375 : Int) * 743917344493644777845231577528247605936075364592952136913799500001839256801113993376716156496079337192779063522702887281210317041010040797610726240852222521 * (940621973320289543520256 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G005082E2LogY) * q11EdgeS003G005082E2LogP6) / ((1 : Rat) - (q11EdgeS003G005082E2LogY ^ 2))) = N3.frac (1327889670840955046643744954970718021093245676527039728469586562283634392594708885526090537808693341745593698556713432083364960275216536865234375) (732327322227068776767593130827071098305883267922834516143036989767443979621064553530697544299979075421805678206752084092287126510717373294375938679736631296) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (732327322227068776767593130827071098305883267922834516143036989767443979621064553530697544299979075421805678206752084092287126510717373294375938679736631296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (366163661113534388383796565413535549152941633961417258071518494883721989810532276765348772149989537710902839103376042046143563255358686647187969339868315648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1327889670840955046643744954970718021093245676527039728469586562283634392594708885526090537808693341745593698556713432083364960275216536865234375 : Int) * (366163661113534388383796565413535549152941633961417258071518494883721989810532276765348772149989537710902839103376042046143563255358686647187969339868315648 : Int) = (1327889670840955046643744954970718021093245676527039728469586562283634392594708885526090537808693341745593698556713432083364960275216536865234375 : Int) * 1 * 732327322227068776767593130827071098305883267922834516143036989767443979621064553530697544299979075421805678206752084092287126510717373294375938679736631296 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G005082E2LogY) * q11EdgeS003G005082E2LogP6) / ((1 : Rat) - (q11EdgeS003G005082E2LogY ^ 2)))) = N3.frac (1327889670840955046643744954970718021093245676527039728469586562283634392594708885526090537808693341745593698556713432083364960275216536865234375) (366163661113534388383796565413535549152941633961417258071518494883721989810532276765348772149989537710902839103376042046143563255358686647187969339868315648) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge61 : (q11EdgeS003G005082E2LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS003G005082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS003G005082E2LogK : Rat) = N3.frac (-2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-2 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hBridge66 : (q11EdgeS003G005082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((855490701107 : Int) * 549755813888 - (427745350553 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS003G005082E2LogUp - q11EdgeS003G005082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (855490701106 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (427745350553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (855490701106 : Int) = (1 : Int) * 1099511627776 * (427745350553 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G005082E2LogUp - q11EdgeS003G005082E2LogDown) / q11EdgeS003G005082E2LogDown) = N3.frac (1) (855490701106) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (59948848114228888648376429758973784357289270180164995490297128743617961641553515473170112068352924927725353392177698677270143255296757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (366163661113534388383796565413535549152941633961417258071518494883721989810532276765348772149989537710902839103376042046143563255358686647187969339868315648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (28194601905742147905552335536842237284776505815029128871506924106046593215410985310931855455549194403739518610959955237553054370662618871833473639169860304896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-15043933333855308745770671574339222120864493075381799049707999753183850673983106857558468464267234485897738054747323540139906069848840 : Int) * 366163661113534388383796565413535549152941633961417258071518494883721989810532276765348772149989537710902839103376042046143563255358686647187969339868315648 - (1327889670840955046643744954970718021093245676527039728469586562283634392594708885526090537808693341745593698556713432083364960275216536865234375 : Int) * 59948848114228888648376429758973784357289270180164995490297128743617961641553515473170112068352924927725353392177698677270143255296757) * (28194601905742147905552335536842237284776505815029128871506924106046593215410985310931855455549194403739518610959955237553054370662618871833473639169860304896 : Int) = (-7075327129597178879265075712909065546933080504052715490182103298741132877043651442214385219729833622843656376315135862678709929275953061658770680816322098395 : Int) * 59948848114228888648376429758973784357289270180164995490297128743617961641553515473170112068352924927725353392177698677270143255296757 * 366163661113534388383796565413535549152941633961417258071518494883721989810532276765348772149989537710902839103376042046143563255358686647187969339868315648 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G005082E2LogY * q11EdgeS003G005082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS003G005082E2LogY) * q11EdgeS003G005082E2LogP6) / ((1 : Rat) - (q11EdgeS003G005082E2LogY ^ 2))))) = N3.frac (-7075327129597178879265075712909065546933080504052715490182103298741132877043651442214385219729833622843656376315135862678709929275953061658770680816322098395) (28194601905742147905552335536842237284776505815029128871506924106046593215410985310931855455549194403739518610959955237553054370662618871833473639169860304896) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G005082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (28194601905742147905552335536842237284776505815029128871506924106046593215410985310931855455549194403739518610959955237553054370662618871833473639169860304896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (13444233849402498200203101890965574877155545146479191241982900670073792083459370284524848678373906328077086739997842425133254227954205928723084277710848000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-7075327129597178879265075712909065546933080504052715490182103298741132877043651442214385219729833622843656376315135862678709929275953061658770680816322098395 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 28194601905742147905552335536842237284776505815029128871506924106046593215410985310931855455549194403739518610959955237553054370662618871833473639169860304896) * (13444233849402498200203101890965574877155545146479191241982900670073792083459370284524848678373906328077086739997842425133254227954205928723084277710848000000000000000000000 : Int) = (-22011444456838436275040783935669840635938564188998181123548527035321927315598283208016505324375578884712221120285546075881792453335304504420467766645515196213547235836817303 : Int) * 28194601905742147905552335536842237284776505815029128871506924106046593215410985310931855455549194403739518610959955237553054370662618871833473639169860304896 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G005082E2LogY * q11EdgeS003G005082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS003G005082E2LogY) * q11EdgeS003G005082E2LogP6) / ((1 : Rat) - (q11EdgeS003G005082E2LogY ^ 2))))) + ((q11EdgeS003G005082E2LogK : Rat) * L2.hi)) = N3.frac (-22011444456838436275040783935669840635938564188998181123548527035321927315598283208016505324375578884712221120285546075881792453335304504420467766645515196213547235836817303) (13444233849402498200203101890965574877155545146479191241982900670073792083459370284524848678373906328077086739997842425133254227954205928723084277710848000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (59948848114228888648376429758973784357289270180164995490297128743617961641553515473170112068352924927725353392177698677270143255296757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (366163661113534388383796565413535549152941633961417258071518494883721989810532276765348772149989537710902839103376042046143563255358686647187969339868315648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (28194601905742147905552335536842237284776505815029128871506924106046593215410985310931855455549194403739518610959955237553054370662618871833473639169860304896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-15043933333855308745770671574339222120864493075381799049707999753183850673983106857558468464267234485897738054747323540139906069848840 : Int) * 366163661113534388383796565413535549152941633961417258071518494883721989810532276765348772149989537710902839103376042046143563255358686647187969339868315648 + (1327889670840955046643744954970718021093245676527039728469586562283634392594708885526090537808693341745593698556713432083364960275216536865234375 : Int) * 59948848114228888648376429758973784357289270180164995490297128743617961641553515473170112068352924927725353392177698677270143255296757) * (28194601905742147905552335536842237284776505815029128871506924106046593215410985310931855455549194403739518610959955237553054370662618871833473639169860304896 : Int) = (-7075327129392683869955568635725928823867589928804355655996939180556816546451971745754800051358815680021117601686314433100976060735114857776387334139076004645 : Int) * 59948848114228888648376429758973784357289270180164995490297128743617961641553515473170112068352924927725353392177698677270143255296757 * 366163661113534388383796565413535549152941633961417258071518494883721989810532276765348772149989537710902839103376042046143563255358686647187969339868315648 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G005082E2LogY * q11EdgeS003G005082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G005082E2LogY) * q11EdgeS003G005082E2LogP6) / ((1 : Rat) - (q11EdgeS003G005082E2LogY ^ 2))))) = N3.frac (-7075327129392683869955568635725928823867589928804355655996939180556816546451971745754800051358815680021117601686314433100976060735114857776387334139076004645) (28194601905742147905552335536842237284776505815029128871506924106046593215410985310931855455549194403739518610959955237553054370662618871833473639169860304896) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (28194601905742147905552335536842237284776505815029128871506924106046593215410985310931855455549194403739518610959955237553054370662618871833473639169860304896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (855490701106 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (28194601905742147905552335536842237284776505815029128871506924106046593215410985310931855455549194403739518610959955237553054370662618871833473639169860304896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-7075327129392683869955568635725928823867589928804355655996939180556816546451971745754800051358815680021117601686314433100976060735114857776387334139076004645 : Int) * 855490701106 + (1 : Int) * 28194601905742147905552335536842237284776505815029128871506924106046593215410985310931855455549194403739518610959955237553054370662618871833473639169860304896) * (28194601905742147905552335536842237284776505815029128871506924106046593215410985310931855455549194403739518610959955237553054370662618871833473639169860304896 : Int) = (-7075327129359726642168882639053518915475649632313358690283593045066920398832574534366812233939155443633504068355047417870326988346069389125029311727574043429 : Int) * 28194601905742147905552335536842237284776505815029128871506924106046593215410985310931855455549194403739518610959955237553054370662618871833473639169860304896 * 855490701106 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G005082E2LogY * q11EdgeS003G005082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G005082E2LogY) * q11EdgeS003G005082E2LogP6) / ((1 : Rat) - (q11EdgeS003G005082E2LogY ^ 2))))) + ((q11EdgeS003G005082E2LogUp - q11EdgeS003G005082E2LogDown) / q11EdgeS003G005082E2LogDown)) = N3.frac (-7075327129359726642168882639053518915475649632313358690283593045066920398832574534366812233939155443633504068355047417870326988346069389125029311727574043429) (28194601905742147905552335536842237284776505815029128871506924106046593215410985310931855455549194403739518610959955237553054370662618871833473639169860304896) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G005082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (28194601905742147905552335536842237284776505815029128871506924106046593215410985310931855455549194403739518610959955237553054370662618871833473639169860304896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (13444233849402498200203101890965574877155545146479191241982900670073792083459370284524848678373906328077086739997842425133254227954205928723084277710848000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-7075327129359726642168882639053518915475649632313358690283593045066920398832574534366812233939155443633504068355047417870326988346069389125029311727574043429 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 28194601905742147905552335536842237284776505815029128871506924106046593215410985310931855455549194403739518610959955237553054370662618871833473639169860304896) * (13444233849402498200203101890965574877155545146479191241982900670073792083459370284524848678373906328077086739997842425133254227954205928723084277710848000000000000000000000 : Int) = (-22011444456725210225067972104354308463130615340839801914760578777253713501838436160182268143560120515537256206501906724220176138374918427012226743662882896451933891988426857 : Int) * 28194601905742147905552335536842237284776505815029128871506924106046593215410985310931855455549194403739518610959955237553054370662618871833473639169860304896 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G005082E2LogY * q11EdgeS003G005082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G005082E2LogY) * q11EdgeS003G005082E2LogP6) / ((1 : Rat) - (q11EdgeS003G005082E2LogY ^ 2))))) + ((q11EdgeS003G005082E2LogUp - q11EdgeS003G005082E2LogDown) / q11EdgeS003G005082E2LogDown)) + ((q11EdgeS003G005082E2LogK : Rat) * L2.lo)) = N3.frac (-22011444456725210225067972104354308463130615340839801914760578777253713501838436160182268143560120515537256206501906724220176138374918427012226743662882896451933891988426857) (13444233849402498200203101890965574877155545146479191241982900670073792083459370284524848678373906328077086739997842425133254227954205928723084277710848000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (13444233849402498200203101890965574877155545146479191241982900670073792083459370284524848678373906328077086739997842425133254227954205928723084277710848000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-1800164992334 : Int) * 13444233849402498200203101890965574877155545146479191241982900670073792083459370284524848678373906328077086739997842425133254227954205928723084277710848000000000000000000000 ≤ (-22011444456838436275040783935669840635938564188998181123548527035321927315598283208016505324375578884712221120285546075881792453335304504420467766645515196213547235836817303 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6710239636527326897606856061293203359652771358550797768515638175920751084866638458309486356294054983662000598705731266363028198874857558434884429737879021995645667347791872 rfl
  have hInt115 : (-22011444456838436275040783935669840635938564188998181123548527035321927315598283208016505324375578884712221120285546075881792453335304504420467766645515196213547235836817303 : Int) * 1099511627776 < ((-1800164992334 : Int)+1) * 13444233849402498200203101890965574877155545146479191241982900670073792083459370284524848678373906328077086739997842425133254227954205928723084277710848000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6733994212875171302596245829672371517502773787928393473467262494153040998592731826215362322079851344415086141292111158770226029079348370288199847972968978004354332652208127 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G005082E2LogY * q11EdgeS003G005082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS003G005082E2LogY) * q11EdgeS003G005082E2LogP6) / ((1 : Rat) - (q11EdgeS003G005082E2LogY ^ 2))))) + ((q11EdgeS003G005082E2LogK : Rat) * L2.hi))) = N3.frac (-1800164992334) 1099511627776 := root129_rdn_cert (-1800164992334 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (13444233849402498200203101890965574877155545146479191241982900670073792083459370284524848678373906328077086739997842425133254227954205928723084277710848000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-1800164992324 : Int)-1) * 13444233849402498200203101890965574877155545146479191241982900670073792083459370284524848678373906328077086739997842425133254227954205928723084277710848000000000000000000000 < (-22011444456725210225067972104354308463130615340839801914760578777253713501838436160182268143560120515537256206501906724220176138374918427012226743662882896451933891988426857 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10205493504157900289271249838368992135616648748550029830515027757154956646742563999251718806056912532905022561518194241416537075829630656500592418506111476661821106414419967 rfl
  have hInt119 : (-22011444456725210225067972104354308463130615340839801914760578777253713501838436160182268143560120515537256206501906724220176138374918427012226743662882896451933891988426857 : Int) * 1099511627776 ≤ (-1800164992324 : Int) * 13444233849402498200203101890965574877155545146479191241982900670073792083459370284524848678373906328077086739997842425133254227954205928723084277710848000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3238740345244597910931852052596582741538896397929161411467872912918835436716806285273129872316993795172064178479648183716717152124575272222491859204736523338178893585580032 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G005082E2LogY * q11EdgeS003G005082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G005082E2LogY) * q11EdgeS003G005082E2LogP6) / ((1 : Rat) - (q11EdgeS003G005082E2LogY ^ 2))))) + ((q11EdgeS003G005082E2LogUp - q11EdgeS003G005082E2LogDown) / q11EdgeS003G005082E2LogDown)) + ((q11EdgeS003G005082E2LogK : Rat) * L2.lo))) = N3.frac (-1800164992324) 1099511627776 := root129_rup_cert (-1800164992324 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G005082E2LogPositive.lo = N3.frac (-900082496167) (549755813888) := rfl
  have hBridge122 : q11EdgeS003G005082E2LogPositive.hi = N3.frac (-450041248081) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-1800164992334 : Int) * 549755813888 = (-900082496167 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G005082E2LogY * q11EdgeS003G005082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS003G005082E2LogY) * q11EdgeS003G005082E2LogP6) / ((1 : Rat) - (q11EdgeS003G005082E2LogY ^ 2))))) + ((q11EdgeS003G005082E2LogK : Rat) * L2.hi))) = q11EdgeS003G005082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-1800164992324 : Int) * 274877906944 = (-450041248081 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G005082E2LogY * q11EdgeS003G005082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G005082E2LogY) * q11EdgeS003G005082E2LogP6) / ((1 : Rat) - (q11EdgeS003G005082E2LogY ^ 2))))) + ((q11EdgeS003G005082E2LogUp - q11EdgeS003G005082E2LogDown) / q11EdgeS003G005082E2LogDown)) + ((q11EdgeS003G005082E2LogK : Rat) * L2.lo))) = q11EdgeS003G005082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G005082E2LogValue : QI := ⟨((-900082496167 : Rat) / 549755813888), ((-450041248081 : Rat) / 274877906944)⟩
theorem q11EdgeS003G005082E2LogValue_exact : logI q11EdgeS003G005082E2LogArgument = q11EdgeS003G005082E2LogValue := by
  refine q11LogI082_exact q11EdgeS003G005082E2LogArgument q11EdgeS003G005082E2LogK q11EdgeS003G005082E2LogPositive q11EdgeS003G005082E2LogValue q11EdgeS003G005082E2LogK_exact q11EdgeS003G005082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G005082E2LogArgument = N3.frac (495399797692563716798052331447464429121) (2546832302238645700942492969128025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2546832302238645700942492969128025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2546832302238645700942492969128024999999 rfl
  have hInt7 : (0 : Int) * 2546832302238645700942492969128025000000 < (495399797692563716798052331447464429121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 495399797692563716798052331447464429120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G005082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G005082E2LogPositive.lo = N3.frac (-900082496167) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G005082E2LogPositive.hi = N3.frac (-450041248081) (274877906944) := rfl
  have hBridge11 : q11EdgeS003G005082E2LogValue.lo = N3.frac (-900082496167) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G005082E2LogValue.hi = N3.frac (-450041248081) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-900082496167 : Int) * 549755813888 = (-900082496167 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G005082E2LogPositive.lo = q11EdgeS003G005082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-450041248081 : Int) * 274877906944 = (-450041248081 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS003G005082E2LogPositive.hi = q11EdgeS003G005082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G005082E2AtanMagnitude : Rat := ((19317684133314355489 : Rat) / 11055626505000000000)
def q11EdgeS003G005082E2AtanReduced : Rat := ((11055626505000000000 : Rat) / 19317684133314355489)
def q11EdgeS003G005082E2AtanRatio : Rat := ((2793568876685644511 : Rat) / 49690994771628710978)
def q11EdgeS003G005082E2AtanDown : Rat := ((30906620777 : Rat) / 549755813888)
def q11EdgeS003G005082E2AtanUp : Rat := ((61813241555 : Rat) / 1099511627776)
def q11EdgeS003G005082E2AtanIndex : Nat := 2
theorem q11EdgeS003G005082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G005082E2AtanArgument = q11EdgeS003G005082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS003G005082E2AtanArgument = N3.frac (19317684133314355489) (11055626505000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (11055626505000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11055626504999999999 rfl
  have hInt5 : (0 : Int) * 11055626505000000000 ≤ (19317684133314355489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19317684133314355489 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G005082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G005082E2AtanMagnitude = N3.frac (19317684133314355489) (11055626505000000000) := rfl
  have hInt8 : (11055626505000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11055626505000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19317684133314355489 : Int) * 11055626505000000000 = (19317684133314355489 : Int) * 11055626505000000000 := rfl
  have hBridge11 : q11EdgeS003G005082E2AtanArgument = q11EdgeS003G005082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G005082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS003G005082E2AtanMagnitude = q11EdgeS003G005082E2AtanReduced := by
  have hBridge1 : q11EdgeS003G005082E2AtanMagnitude = N3.frac (19317684133314355489) (11055626505000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (11055626505000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11055626504999999999 rfl
  have hInt5 : (1 : Int) * 11055626505000000000 < (19317684133314355489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8262057628314355488 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G005082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (11055626505000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19317684133314355489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19317684133314355489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 11055626505000000000 * (19317684133314355489 : Int) = (11055626505000000000 : Int) * 1 * (19317684133314355489 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G005082E2AtanMagnitude) = N3.frac (11055626505000000000) (19317684133314355489) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G005082E2AtanReduced = N3.frac (11055626505000000000) (19317684133314355489) := rfl
  have hInt14 : (19317684133314355489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (19317684133314355489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11055626505000000000 : Int) * 19317684133314355489 = (11055626505000000000 : Int) * 19317684133314355489 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G005082E2AtanMagnitude) = q11EdgeS003G005082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G005082E2AtanIndex_exact : atIdx q11EdgeS003G005082E2AtanReduced = q11EdgeS003G005082E2AtanIndex := by
  have hBridge1 : q11EdgeS003G005082E2AtanReduced = N3.frac (11055626505000000000) (19317684133314355489) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (19317684133314355489 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19317684133314355488 rfl
  have hInt12 : (1 : Int) * 19317684133314355489 ≤ (11055626505000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 69127327906685644511 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G005082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (19317684133314355489 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19317684133314355488 rfl
  have hInt24 : (3 : Int) * 19317684133314355489 ≤ (11055626505000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30491959640056933533 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS003G005082E2AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (19317684133314355489 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19317684133314355488 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (11055626505000000000 : Int) * 8 < (5 : Int) * 19317684133314355489 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8143408626571777444 rfl
  have hBridge37 : q11EdgeS003G005082E2AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS003G005082E2AtanIndex]
theorem q11EdgeS003G005082E2AtanRatio_exact : (q11EdgeS003G005082E2AtanReduced - (q11EdgeS003G005082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS003G005082E2AtanReduced * ((q11EdgeS003G005082E2AtanIndex : Rat) / 4)) = q11EdgeS003G005082E2AtanRatio := by
  have hBridge1 : q11EdgeS003G005082E2AtanReduced = N3.frac (11055626505000000000) (19317684133314355489) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS003G005082E2AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS003G005082E2AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS003G005082E2AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G005082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (19317684133314355489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (38635368266628710978 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((11055626505000000000 : Int) * 2 - (1 : Int) * 19317684133314355489) * (38635368266628710978 : Int) = (2793568876685644511 : Int) * 19317684133314355489 * 2 := rfl
  have hBridge16 : (q11EdgeS003G005082E2AtanReduced - ((q11EdgeS003G005082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (2793568876685644511) (38635368266628710978) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (19317684133314355489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19317684133314355489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11055626505000000000 : Int) * (1 : Int) * (19317684133314355489 : Int) = (5527813252500000000 : Int) * 19317684133314355489 * 2 := rfl
  have hBridge22 : (q11EdgeS003G005082E2AtanReduced * ((q11EdgeS003G005082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (5527813252500000000) (19317684133314355489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (19317684133314355489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19317684133314355489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 19317684133314355489 + (5527813252500000000 : Int) * 1) * (19317684133314355489 : Int) = (24845497385814355489 : Int) * 1 * 19317684133314355489 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G005082E2AtanReduced * ((q11EdgeS003G005082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (24845497385814355489) (19317684133314355489) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (38635368266628710978 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (19317684133314355489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (49690994771628710978 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (24845497385814355489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (2793568876685644511 : Int) * 19317684133314355489 * (49690994771628710978 : Int) = (2793568876685644511 : Int) * 38635368266628710978 * (24845497385814355489 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G005082E2AtanReduced - ((q11EdgeS003G005082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G005082E2AtanReduced * ((q11EdgeS003G005082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (2793568876685644511) (49690994771628710978) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G005082E2AtanRatio = N3.frac (2793568876685644511) (49690994771628710978) := rfl
  have hInt35 : (49690994771628710978 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (49690994771628710978 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (2793568876685644511 : Int) * 49690994771628710978 = (2793568876685644511 : Int) * 49690994771628710978 := rfl
  have hBridge38 : ((q11EdgeS003G005082E2AtanReduced - ((q11EdgeS003G005082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G005082E2AtanReduced * ((q11EdgeS003G005082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G005082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G005082E2AtanDown_exact : rdn q11EdgeS003G005082E2AtanRatio = q11EdgeS003G005082E2AtanDown := by
  have hBridge1 : q11EdgeS003G005082E2AtanRatio = N3.frac (2793568876685644511) (49690994771628710978) := rfl
  have hInt2 : 0 < (49690994771628710978 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (61813241554 : Int) * 49690994771628710978 ≤ (2793568876685644511 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31768234456523957724 rfl
  have hInt4 : (2793568876685644511 : Int) * 1099511627776 < ((61813241554 : Int)+1) * 49690994771628710978 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17922760315104753253 rfl
  have hBridge5 : (rdn q11EdgeS003G005082E2AtanRatio) = N3.frac (61813241554) 1099511627776 := root129_rdn_cert (61813241554 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G005082E2AtanDown = N3.frac (30906620777) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (61813241554 : Int) * 549755813888 = (30906620777 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G005082E2AtanRatio) = q11EdgeS003G005082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G005082E2AtanUp_exact : rup q11EdgeS003G005082E2AtanRatio = q11EdgeS003G005082E2AtanUp := by
  have hBridge1 : q11EdgeS003G005082E2AtanRatio = N3.frac (2793568876685644511) (49690994771628710978) := rfl
  have hInt2 : 0 < (49690994771628710978 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((61813241555 : Int)-1) * 49690994771628710978 < (2793568876685644511 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31768234456523957723 rfl
  have hInt4 : (2793568876685644511 : Int) * 1099511627776 ≤ (61813241555 : Int) * 49690994771628710978 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17922760315104753254 rfl
  have hBridge5 : (rup q11EdgeS003G005082E2AtanRatio) = N3.frac (61813241555) 1099511627776 := root129_rup_cert (61813241555 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G005082E2AtanUp = N3.frac (61813241555) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (61813241555 : Int) * 1099511627776 = (61813241555 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G005082E2AtanRatio) = q11EdgeS003G005082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G005082E2AtanH0 : Rat := ((8728600889860434781138218331592869617191747443357940464935622397080899122985503418700105781243670393269413749936385251157 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS003G005082E2AtanH1 : Rat := ((9618739004059173617641211025458158231698369093494808254696667201093797668511322115584961669914107 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS003G005082E2AtanH2 : Rat := ((19088556335772968295798238607738519848241487694343884552662790234248397237 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS003G005082E2AtanH3 : Rat := ((9020869173537780866170195746285337266126216824095 : Rat) / (693 * 2 ^ 156))
def q11EdgeS003G005082E2AtanH4 : Rat := ((3315949031069550637688423 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G005082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G005082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G005082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G005082E2AtanP1 : Rat := ((955219207853288083729 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G005082E2AtanP2 : Rat := ((912443735051863183092430519639908914545441 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G005082E2AtanP3 : Rat := ((871583781806936219818983012605058029292940494289870765983229489 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G005082E2AtanP4 : Rat := ((832553569635394697982382096896937661013558807761976724375212940342482512219653884481 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G005082E2AtanP5 : Rat := ((795271161282549042574660029622843475345671194572891838372015485621310308384986093171012715987423621709649 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G005082E2AtanP6 : Rat := ((759658288708881004642498762257924346695342573044478875038905984541349019821753092632741706188630707417759326260718398039201121 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G005082E2AtanH6_exact : hsum (-q11EdgeS003G005082E2AtanDown ^ 2) 6 0 = q11EdgeS003G005082E2AtanH6 := by
  have hBridge1 : q11EdgeS003G005082E2AtanDown = N3.frac (30906620777) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30906620777 : Int) * (30906620777 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (955219207853288083729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G005082E2AtanDown * q11EdgeS003G005082E2AtanDown) = N3.frac (955219207853288083729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082E2AtanDown ^ 2) = (q11EdgeS003G005082E2AtanDown * q11EdgeS003G005082E2AtanDown) := pow_two q11EdgeS003G005082E2AtanDown
  have hBridge8 : (q11EdgeS003G005082E2AtanDown ^ 2) = N3.frac (955219207853288083729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G005082E2AtanDown ^ 2)) = N3.frac (-955219207853288083729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (955219207853288083729) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G005082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G005082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G005082E2AtanH5_exact : hsum (-q11EdgeS003G005082E2AtanDown ^ 2) 5 1 = q11EdgeS003G005082E2AtanH5 := by
  have hBridge1 : q11EdgeS003G005082E2AtanDown = N3.frac (30906620777) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30906620777 : Int) * (30906620777 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (955219207853288083729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G005082E2AtanDown * q11EdgeS003G005082E2AtanDown) = N3.frac (955219207853288083729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082E2AtanDown ^ 2) = (q11EdgeS003G005082E2AtanDown * q11EdgeS003G005082E2AtanDown) := pow_two q11EdgeS003G005082E2AtanDown
  have hBridge8 : (q11EdgeS003G005082E2AtanDown ^ 2) = N3.frac (955219207853288083729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G005082E2AtanDown ^ 2)) = N3.frac (-955219207853288083729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (955219207853288083729) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G005082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G005082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-955219207853288083729 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G005082E2AtanDown ^ 2)) * q11EdgeS003G005082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G005082E2AtanDown ^ 2)) * q11EdgeS003G005082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G005082E2AtanDown ^ 2)) * q11EdgeS003G005082E2AtanH6)) = q11EdgeS003G005082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G005082E2AtanDown ^ 2) 5 0 q11EdgeS003G005082E2AtanH6 q11EdgeS003G005082E2AtanH5 q11EdgeS003G005082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_fc80bf3d5aba7022 : q11EdgeS003G005082E2AtanH4 = N3.frac (3315949031069550637688423) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G005082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082E2AtanH4_exact : hsum (-q11EdgeS003G005082E2AtanDown ^ 2) 4 2 = q11EdgeS003G005082E2AtanH4 := by
  have hBridge1 : q11EdgeS003G005082E2AtanDown = N3.frac (30906620777) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30906620777 : Int) * (30906620777 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (955219207853288083729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G005082E2AtanDown * q11EdgeS003G005082E2AtanDown) = N3.frac (955219207853288083729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082E2AtanDown ^ 2) = (q11EdgeS003G005082E2AtanDown * q11EdgeS003G005082E2AtanDown) := pow_two q11EdgeS003G005082E2AtanDown
  have hBridge8 : (q11EdgeS003G005082E2AtanDown ^ 2) = N3.frac (955219207853288083729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G005082E2AtanDown ^ 2)) = N3.frac (-955219207853288083729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (955219207853288083729) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G005082E2AtanH4 = N3.frac (3315949031069550637688423) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_fc80bf3d5aba7022
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G005082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-955219207853288083729 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-955219207853288083729 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G005082E2AtanDown ^ 2)) * q11EdgeS003G005082E2AtanH5) = N3.frac (-955219207853288083729) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-955219207853288083729 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3315949031069550637688423 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G005082E2AtanDown ^ 2)) * q11EdgeS003G005082E2AtanH5)) = N3.frac (3315949031069550637688423) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3315949031069550637688423 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3315949031069550637688423 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G005082E2AtanDown ^ 2)) * q11EdgeS003G005082E2AtanH5)) = q11EdgeS003G005082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G005082E2AtanDown ^ 2) 4 1 q11EdgeS003G005082E2AtanH5 q11EdgeS003G005082E2AtanH4 q11EdgeS003G005082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_153677283c7e7bde : q11EdgeS003G005082E2AtanH3 = N3.frac (9020869173537780866170195746285337266126216824095) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G005082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082E2AtanH3_exact : hsum (-q11EdgeS003G005082E2AtanDown ^ 2) 3 3 = q11EdgeS003G005082E2AtanH3 := by
  have hBridge1 : q11EdgeS003G005082E2AtanDown = N3.frac (30906620777) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30906620777 : Int) * (30906620777 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (955219207853288083729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G005082E2AtanDown * q11EdgeS003G005082E2AtanDown) = N3.frac (955219207853288083729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082E2AtanDown ^ 2) = (q11EdgeS003G005082E2AtanDown * q11EdgeS003G005082E2AtanDown) := pow_two q11EdgeS003G005082E2AtanDown
  have hBridge8 : (q11EdgeS003G005082E2AtanDown ^ 2) = N3.frac (955219207853288083729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G005082E2AtanDown ^ 2)) = N3.frac (-955219207853288083729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (955219207853288083729) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G005082E2AtanH3 = N3.frac (9020869173537780866170195746285337266126216824095) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_153677283c7e7bde
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G005082E2AtanH4 = N3.frac (3315949031069550637688423) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_fc80bf3d5aba7022
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-955219207853288083729 : Int) * (3315949031069550637688423 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-3167458206740134316443450878094845427837969367 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G005082E2AtanDown ^ 2)) * q11EdgeS003G005082E2AtanH4) = N3.frac (-3167458206740134316443450878094845427837969367) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-3167458206740134316443450878094845427837969367 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9020869173537780866170195746285337266126216824095 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G005082E2AtanDown ^ 2)) * q11EdgeS003G005082E2AtanH4)) = N3.frac (9020869173537780866170195746285337266126216824095) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9020869173537780866170195746285337266126216824095 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9020869173537780866170195746285337266126216824095 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G005082E2AtanDown ^ 2)) * q11EdgeS003G005082E2AtanH4)) = q11EdgeS003G005082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G005082E2AtanDown ^ 2) 3 2 q11EdgeS003G005082E2AtanH4 q11EdgeS003G005082E2AtanH3 q11EdgeS003G005082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_57e14d3c965b6248 : q11EdgeS003G005082E2AtanH2 = N3.frac (19088556335772968295798238607738519848241487694343884552662790234248397237) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G005082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082E2AtanH2_exact : hsum (-q11EdgeS003G005082E2AtanDown ^ 2) 2 4 = q11EdgeS003G005082E2AtanH2 := by
  have hBridge1 : q11EdgeS003G005082E2AtanDown = N3.frac (30906620777) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30906620777 : Int) * (30906620777 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (955219207853288083729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G005082E2AtanDown * q11EdgeS003G005082E2AtanDown) = N3.frac (955219207853288083729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082E2AtanDown ^ 2) = (q11EdgeS003G005082E2AtanDown * q11EdgeS003G005082E2AtanDown) := pow_two q11EdgeS003G005082E2AtanDown
  have hBridge8 : (q11EdgeS003G005082E2AtanDown ^ 2) = N3.frac (955219207853288083729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G005082E2AtanDown ^ 2)) = N3.frac (-955219207853288083729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (955219207853288083729) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G005082E2AtanH2 = N3.frac (19088556335772968295798238607738519848241487694343884552662790234248397237) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_57e14d3c965b6248
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G005082E2AtanH3 = N3.frac (9020869173537780866170195746285337266126216824095) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_153677283c7e7bde
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-955219207853288083729 : Int) * (9020869173537780866170195746285337266126216824095 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-8616907506094904594180928498678941190597275302485395649545382824650255 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G005082E2AtanDown ^ 2)) * q11EdgeS003G005082E2AtanH3) = N3.frac (-8616907506094904594180928498678941190597275302485395649545382824650255) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-8616907506094904594180928498678941190597275302485395649545382824650255 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19088556335772968295798238607738519848241487694343884552662790234248397237 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G005082E2AtanDown ^ 2)) * q11EdgeS003G005082E2AtanH3)) = N3.frac (19088556335772968295798238607738519848241487694343884552662790234248397237) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19088556335772968295798238607738519848241487694343884552662790234248397237 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19088556335772968295798238607738519848241487694343884552662790234248397237 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G005082E2AtanDown ^ 2)) * q11EdgeS003G005082E2AtanH3)) = q11EdgeS003G005082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G005082E2AtanDown ^ 2) 2 3 q11EdgeS003G005082E2AtanH3 q11EdgeS003G005082E2AtanH2 q11EdgeS003G005082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b342e942c5c1d366 : q11EdgeS003G005082E2AtanH1 = N3.frac (9618739004059173617641211025458158231698369093494808254696667201093797668511322115584961669914107) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G005082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082E2AtanH1_exact : hsum (-q11EdgeS003G005082E2AtanDown ^ 2) 1 5 = q11EdgeS003G005082E2AtanH1 := by
  have hBridge1 : q11EdgeS003G005082E2AtanDown = N3.frac (30906620777) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30906620777 : Int) * (30906620777 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (955219207853288083729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G005082E2AtanDown * q11EdgeS003G005082E2AtanDown) = N3.frac (955219207853288083729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082E2AtanDown ^ 2) = (q11EdgeS003G005082E2AtanDown * q11EdgeS003G005082E2AtanDown) := pow_two q11EdgeS003G005082E2AtanDown
  have hBridge8 : (q11EdgeS003G005082E2AtanDown ^ 2) = N3.frac (955219207853288083729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G005082E2AtanDown ^ 2)) = N3.frac (-955219207853288083729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (955219207853288083729) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G005082E2AtanH1 = N3.frac (9618739004059173617641211025458158231698369093494808254696667201093797668511322115584961669914107) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b342e942c5c1d366
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G005082E2AtanH2 = N3.frac (19088556335772968295798238607738519848241487694343884552662790234248397237) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_57e14d3c965b6248
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-955219207853288083729 : Int) * (19088556335772968295798238607738519848241487694343884552662790234248397237 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-18233755662119918164453312924000722856801700731496234712836927947857734913052240963949308256773 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G005082E2AtanDown ^ 2)) * q11EdgeS003G005082E2AtanH2) = N3.frac (-18233755662119918164453312924000722856801700731496234712836927947857734913052240963949308256773) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-18233755662119918164453312924000722856801700731496234712836927947857734913052240963949308256773 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9618739004059173617641211025458158231698369093494808254696667201093797668511322115584961669914107 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G005082E2AtanDown ^ 2)) * q11EdgeS003G005082E2AtanH2)) = N3.frac (9618739004059173617641211025458158231698369093494808254696667201093797668511322115584961669914107) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9618739004059173617641211025458158231698369093494808254696667201093797668511322115584961669914107 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9618739004059173617641211025458158231698369093494808254696667201093797668511322115584961669914107 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G005082E2AtanDown ^ 2)) * q11EdgeS003G005082E2AtanH2)) = q11EdgeS003G005082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G005082E2AtanDown ^ 2) 1 4 q11EdgeS003G005082E2AtanH2 q11EdgeS003G005082E2AtanH1 q11EdgeS003G005082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_af6838fad871eb12 : q11EdgeS003G005082E2AtanH0 = N3.frac (8728600889860434781138218331592869617191747443357940464935622397080899122985503418700105781243670393269413749936385251157) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G005082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082E2AtanH0_exact : hsum (-q11EdgeS003G005082E2AtanDown ^ 2) 0 6 = q11EdgeS003G005082E2AtanH0 := by
  have hBridge1 : q11EdgeS003G005082E2AtanDown = N3.frac (30906620777) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30906620777 : Int) * (30906620777 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (955219207853288083729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G005082E2AtanDown * q11EdgeS003G005082E2AtanDown) = N3.frac (955219207853288083729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082E2AtanDown ^ 2) = (q11EdgeS003G005082E2AtanDown * q11EdgeS003G005082E2AtanDown) := pow_two q11EdgeS003G005082E2AtanDown
  have hBridge8 : (q11EdgeS003G005082E2AtanDown ^ 2) = N3.frac (955219207853288083729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G005082E2AtanDown ^ 2)) = N3.frac (-955219207853288083729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (955219207853288083729) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G005082E2AtanH0 = N3.frac (8728600889860434781138218331592869617191747443357940464935622397080899122985503418700105781243670393269413749936385251157) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_af6838fad871eb12
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G005082E2AtanH1 = N3.frac (9618739004059173617641211025458158231698369093494808254696667201093797668511322115584961669914107) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b342e942c5c1d366
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-955219207853288083729 : Int) * (9618739004059173617641211025458158231698369093494808254696667201093797668511322115584961669914107 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-9188004252004928976781601014978180222735537260476988148591148244632137061718006487121903439608499235864073194054265003 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G005082E2AtanDown ^ 2)) * q11EdgeS003G005082E2AtanH1) = N3.frac (-9188004252004928976781601014978180222735537260476988148591148244632137061718006487121903439608499235864073194054265003) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-9188004252004928976781601014978180222735537260476988148591148244632137061718006487121903439608499235864073194054265003 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8728600889860434781138218331592869617191747443357940464935622397080899122985503418700105781243670393269413749936385251157 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G005082E2AtanDown ^ 2)) * q11EdgeS003G005082E2AtanH1)) = N3.frac (8728600889860434781138218331592869617191747443357940464935622397080899122985503418700105781243670393269413749936385251157) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8728600889860434781138218331592869617191747443357940464935622397080899122985503418700105781243670393269413749936385251157 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8728600889860434781138218331592869617191747443357940464935622397080899122985503418700105781243670393269413749936385251157 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G005082E2AtanDown ^ 2)) * q11EdgeS003G005082E2AtanH1)) = q11EdgeS003G005082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G005082E2AtanDown ^ 2) 0 5 q11EdgeS003G005082E2AtanH1 q11EdgeS003G005082E2AtanH0 q11EdgeS003G005082E2AtanH1_exact hBridge33
theorem q11EdgeS003G005082E2AtanP0_exact : (q11EdgeS003G005082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G005082E2AtanP0 := by
  have hBridge1 : q11EdgeS003G005082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G005082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_563f6797088e5672 : q11EdgeS003G005082E2AtanP1 = N3.frac (955219207853288083729) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G005082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082E2AtanP1_exact : (q11EdgeS003G005082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G005082E2AtanP1 := by
  have hBridge1 : q11EdgeS003G005082E2AtanP1 = N3.frac (955219207853288083729) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_563f6797088e5672
  have hBridge2 : q11EdgeS003G005082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G005082E2AtanDown = N3.frac (30906620777) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30906620777 : Int) * (30906620777 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (955219207853288083729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G005082E2AtanDown * q11EdgeS003G005082E2AtanDown) = N3.frac (955219207853288083729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082E2AtanDown ^ 2) = (q11EdgeS003G005082E2AtanDown * q11EdgeS003G005082E2AtanDown) := pow_two q11EdgeS003G005082E2AtanDown
  have hBridge10 : (q11EdgeS003G005082E2AtanDown ^ 2) = N3.frac (955219207853288083729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (955219207853288083729 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (955219207853288083729 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G005082E2AtanP0 * (q11EdgeS003G005082E2AtanDown ^ 2)) = N3.frac (955219207853288083729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (955219207853288083729 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (955219207853288083729 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G005082E2AtanP0 * (q11EdgeS003G005082E2AtanDown ^ 2)) = q11EdgeS003G005082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082E2AtanDown ^ 2) 0 q11EdgeS003G005082E2AtanP0 q11EdgeS003G005082E2AtanP1 q11EdgeS003G005082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_8ceb5613b35a31dc : q11EdgeS003G005082E2AtanP2 = N3.frac (912443735051863183092430519639908914545441) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G005082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082E2AtanP2_exact : (q11EdgeS003G005082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G005082E2AtanP2 := by
  have hBridge1 : q11EdgeS003G005082E2AtanP2 = N3.frac (912443735051863183092430519639908914545441) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_8ceb5613b35a31dc
  have hBridge2 : q11EdgeS003G005082E2AtanP1 = N3.frac (955219207853288083729) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_563f6797088e5672
  have hBridge3 : q11EdgeS003G005082E2AtanDown = N3.frac (30906620777) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30906620777 : Int) * (30906620777 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (955219207853288083729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G005082E2AtanDown * q11EdgeS003G005082E2AtanDown) = N3.frac (955219207853288083729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082E2AtanDown ^ 2) = (q11EdgeS003G005082E2AtanDown * q11EdgeS003G005082E2AtanDown) := pow_two q11EdgeS003G005082E2AtanDown
  have hBridge10 : (q11EdgeS003G005082E2AtanDown ^ 2) = N3.frac (955219207853288083729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (955219207853288083729 : Int) * (955219207853288083729 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (912443735051863183092430519639908914545441 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G005082E2AtanP1 * (q11EdgeS003G005082E2AtanDown ^ 2)) = N3.frac (912443735051863183092430519639908914545441) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (912443735051863183092430519639908914545441 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (912443735051863183092430519639908914545441 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G005082E2AtanP1 * (q11EdgeS003G005082E2AtanDown ^ 2)) = q11EdgeS003G005082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082E2AtanDown ^ 2) 1 q11EdgeS003G005082E2AtanP1 q11EdgeS003G005082E2AtanP2 q11EdgeS003G005082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a0020740d21532b8 : q11EdgeS003G005082E2AtanP3 = N3.frac (871583781806936219818983012605058029292940494289870765983229489) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G005082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082E2AtanP3_exact : (q11EdgeS003G005082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G005082E2AtanP3 := by
  have hBridge1 : q11EdgeS003G005082E2AtanP3 = N3.frac (871583781806936219818983012605058029292940494289870765983229489) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a0020740d21532b8
  have hBridge2 : q11EdgeS003G005082E2AtanP2 = N3.frac (912443735051863183092430519639908914545441) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_8ceb5613b35a31dc
  have hBridge3 : q11EdgeS003G005082E2AtanDown = N3.frac (30906620777) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30906620777 : Int) * (30906620777 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (955219207853288083729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G005082E2AtanDown * q11EdgeS003G005082E2AtanDown) = N3.frac (955219207853288083729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082E2AtanDown ^ 2) = (q11EdgeS003G005082E2AtanDown * q11EdgeS003G005082E2AtanDown) := pow_two q11EdgeS003G005082E2AtanDown
  have hBridge10 : (q11EdgeS003G005082E2AtanDown ^ 2) = N3.frac (955219207853288083729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (912443735051863183092430519639908914545441 : Int) * (955219207853288083729 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (871583781806936219818983012605058029292940494289870765983229489 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G005082E2AtanP2 * (q11EdgeS003G005082E2AtanDown ^ 2)) = N3.frac (871583781806936219818983012605058029292940494289870765983229489) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (871583781806936219818983012605058029292940494289870765983229489 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (871583781806936219818983012605058029292940494289870765983229489 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G005082E2AtanP2 * (q11EdgeS003G005082E2AtanDown ^ 2)) = q11EdgeS003G005082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082E2AtanDown ^ 2) 2 q11EdgeS003G005082E2AtanP2 q11EdgeS003G005082E2AtanP3 q11EdgeS003G005082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_98678f3e3ddc68ea : q11EdgeS003G005082E2AtanP4 = N3.frac (832553569635394697982382096896937661013558807761976724375212940342482512219653884481) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G005082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082E2AtanP4_exact : (q11EdgeS003G005082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G005082E2AtanP4 := by
  have hBridge1 : q11EdgeS003G005082E2AtanP4 = N3.frac (832553569635394697982382096896937661013558807761976724375212940342482512219653884481) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_98678f3e3ddc68ea
  have hBridge2 : q11EdgeS003G005082E2AtanP3 = N3.frac (871583781806936219818983012605058029292940494289870765983229489) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a0020740d21532b8
  have hBridge3 : q11EdgeS003G005082E2AtanDown = N3.frac (30906620777) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30906620777 : Int) * (30906620777 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (955219207853288083729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G005082E2AtanDown * q11EdgeS003G005082E2AtanDown) = N3.frac (955219207853288083729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082E2AtanDown ^ 2) = (q11EdgeS003G005082E2AtanDown * q11EdgeS003G005082E2AtanDown) := pow_two q11EdgeS003G005082E2AtanDown
  have hBridge10 : (q11EdgeS003G005082E2AtanDown ^ 2) = N3.frac (955219207853288083729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (871583781806936219818983012605058029292940494289870765983229489 : Int) * (955219207853288083729 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (832553569635394697982382096896937661013558807761976724375212940342482512219653884481 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G005082E2AtanP3 * (q11EdgeS003G005082E2AtanDown ^ 2)) = N3.frac (832553569635394697982382096896937661013558807761976724375212940342482512219653884481) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (832553569635394697982382096896937661013558807761976724375212940342482512219653884481 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (832553569635394697982382096896937661013558807761976724375212940342482512219653884481 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G005082E2AtanP3 * (q11EdgeS003G005082E2AtanDown ^ 2)) = q11EdgeS003G005082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082E2AtanDown ^ 2) 3 q11EdgeS003G005082E2AtanP3 q11EdgeS003G005082E2AtanP4 q11EdgeS003G005082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_19c546e46ee428bb : q11EdgeS003G005082E2AtanP5 = N3.frac (795271161282549042574660029622843475345671194572891838372015485621310308384986093171012715987423621709649) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G005082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082E2AtanP5_exact : (q11EdgeS003G005082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G005082E2AtanP5 := by
  have hBridge1 : q11EdgeS003G005082E2AtanP5 = N3.frac (795271161282549042574660029622843475345671194572891838372015485621310308384986093171012715987423621709649) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_19c546e46ee428bb
  have hBridge2 : q11EdgeS003G005082E2AtanP4 = N3.frac (832553569635394697982382096896937661013558807761976724375212940342482512219653884481) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_98678f3e3ddc68ea
  have hBridge3 : q11EdgeS003G005082E2AtanDown = N3.frac (30906620777) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30906620777 : Int) * (30906620777 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (955219207853288083729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G005082E2AtanDown * q11EdgeS003G005082E2AtanDown) = N3.frac (955219207853288083729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082E2AtanDown ^ 2) = (q11EdgeS003G005082E2AtanDown * q11EdgeS003G005082E2AtanDown) := pow_two q11EdgeS003G005082E2AtanDown
  have hBridge10 : (q11EdgeS003G005082E2AtanDown ^ 2) = N3.frac (955219207853288083729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (832553569635394697982382096896937661013558807761976724375212940342482512219653884481 : Int) * (955219207853288083729 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (795271161282549042574660029622843475345671194572891838372015485621310308384986093171012715987423621709649 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G005082E2AtanP4 * (q11EdgeS003G005082E2AtanDown ^ 2)) = N3.frac (795271161282549042574660029622843475345671194572891838372015485621310308384986093171012715987423621709649) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (795271161282549042574660029622843475345671194572891838372015485621310308384986093171012715987423621709649 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (795271161282549042574660029622843475345671194572891838372015485621310308384986093171012715987423621709649 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G005082E2AtanP4 * (q11EdgeS003G005082E2AtanDown ^ 2)) = q11EdgeS003G005082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082E2AtanDown ^ 2) 4 q11EdgeS003G005082E2AtanP4 q11EdgeS003G005082E2AtanP5 q11EdgeS003G005082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_5054852ee41a49e4 : q11EdgeS003G005082E2AtanP6 = N3.frac (759658288708881004642498762257924346695342573044478875038905984541349019821753092632741706188630707417759326260718398039201121) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G005082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082E2AtanP6_exact : (q11EdgeS003G005082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G005082E2AtanP6 := by
  have hBridge1 : q11EdgeS003G005082E2AtanP6 = N3.frac (759658288708881004642498762257924346695342573044478875038905984541349019821753092632741706188630707417759326260718398039201121) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_5054852ee41a49e4
  have hBridge2 : q11EdgeS003G005082E2AtanP5 = N3.frac (795271161282549042574660029622843475345671194572891838372015485621310308384986093171012715987423621709649) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_19c546e46ee428bb
  have hBridge3 : q11EdgeS003G005082E2AtanDown = N3.frac (30906620777) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30906620777 : Int) * (30906620777 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (955219207853288083729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G005082E2AtanDown * q11EdgeS003G005082E2AtanDown) = N3.frac (955219207853288083729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082E2AtanDown ^ 2) = (q11EdgeS003G005082E2AtanDown * q11EdgeS003G005082E2AtanDown) := pow_two q11EdgeS003G005082E2AtanDown
  have hBridge10 : (q11EdgeS003G005082E2AtanDown ^ 2) = N3.frac (955219207853288083729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (795271161282549042574660029622843475345671194572891838372015485621310308384986093171012715987423621709649 : Int) * (955219207853288083729 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (759658288708881004642498762257924346695342573044478875038905984541349019821753092632741706188630707417759326260718398039201121 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G005082E2AtanP5 * (q11EdgeS003G005082E2AtanDown ^ 2)) = N3.frac (759658288708881004642498762257924346695342573044478875038905984541349019821753092632741706188630707417759326260718398039201121) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (759658288708881004642498762257924346695342573044478875038905984541349019821753092632741706188630707417759326260718398039201121 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (759658288708881004642498762257924346695342573044478875038905984541349019821753092632741706188630707417759326260718398039201121 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G005082E2AtanP5 * (q11EdgeS003G005082E2AtanDown ^ 2)) = q11EdgeS003G005082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082E2AtanDown ^ 2) 5 q11EdgeS003G005082E2AtanP5 q11EdgeS003G005082E2AtanP6 q11EdgeS003G005082E2AtanP5_exact hBridge19
def q11EdgeS003G005082E2AtanSeries : QI := ⟨((1059934854551578309778878459076496883061360256250162323199008782362173731481342420124281529304088623902179851169118627273500805909929276667250706161614088303 : Rat) / (45045 * 2 ^ 507)), ((1059934854568743897710386097067547418418622101471453195788719867653853462074228945743486421052717891643245591676368497654442229108587231253394314023887017873 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS003G005082E2AtanShifted : QI := ⟨((935614322868994425434299355088514880418906564521204065145078945984584204370188293193303373566081689581584893107131097288269476678973589391894564438453771699937320790443839 : Rat) / (4295825958251953125 * 2 ^ 507)), ((187122864574126292693945694508273689018384223782377859283700155639312489674572816942068703433053287915222723247944066052160649631268451310026513297224730584605902106148493 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS003G005082E2AtanPositive : QI := ⟨((378340342907819433135472484882971390496494507026507066445982030070468202566264625748571090211963493126932472699269144260589087074291414300498481135846923325147147691999603 : Rat) / (859165191650390625 * 2 ^ 507)), ((1891701714540734203721791168328445484839492468545046686782848501177845248865387766675660386337410941540123514687334634009296448712017019385743236787030804460771726022883521 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS003G005082E2AtanValue : QI := ⟨((1155574645511 : Rat) / 1099511627776), ((1155574645513 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_2563b4a0d0616440 : q11EdgeS003G005082E2AtanSeries.lo = N3.frac (1059934854551578309778878459076496883061360256250162323199008782362173731481342420124281529304088623902179851169118627273500805909929276667250706161614088303) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G005082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9b3d2d8ff01cd269 : q11EdgeS003G005082E2AtanSeries.hi = N3.frac (1059934854568743897710386097067547418418622101471453195788719867653853462074228945743486421052717891643245591676368497654442229108587231253394314023887017873) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G005082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082E2AtanSeries_exact : atser q11EdgeS003G005082E2AtanRatio = q11EdgeS003G005082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G005082E2AtanRatio q11EdgeS003G005082E2AtanDown q11EdgeS003G005082E2AtanUp q11EdgeS003G005082E2AtanH0 q11EdgeS003G005082E2AtanP6 q11EdgeS003G005082E2AtanSeries
    q11EdgeS003G005082E2AtanDown_exact q11EdgeS003G005082E2AtanUp_exact q11EdgeS003G005082E2AtanH0_exact q11EdgeS003G005082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G005082E2AtanDown = N3.frac (30906620777) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G005082E2AtanUp = N3.frac (61813241555) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G005082E2AtanH0 = N3.frac (8728600889860434781138218331592869617191747443357940464935622397080899122985503418700105781243670393269413749936385251157) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_af6838fad871eb12
  have hBridge7 : q11EdgeS003G005082E2AtanP6 = N3.frac (759658288708881004642498762257924346695342573044478875038905984541349019821753092632741706188630707417759326260718398039201121) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_5054852ee41a49e4
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (30906620777 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30906620777 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G005082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (30906620777 : Int) * (8728600889860434781138218331592869617191747443357940464935622397080899122985503418700105781243670393269413749936385251157 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (269771557616701202236979906395970459615750497925823153421508347145047060984304838230201219670683440276360223962393366831685299488989 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G005082E2AtanDown * q11EdgeS003G005082E2AtanH0) = N3.frac (269771557616701202236979906395970459615750497925823153421508347145047060984304838230201219670683440276360223962393366831685299488989) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (30906620777 : Int) * (759658288708881004642498762257924346695342573044478875038905984541349019821753092632741706188630707417759326260718398039201121 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (23478470649230166162504485702797548046468426057189130944415038385175298431631578969327100446963963303057928411795040959784529426780291017 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G005082E2AtanDown * q11EdgeS003G005082E2AtanP6) = N3.frac (23478470649230166162504485702797548046468426057189130944415038385175298431631578969327100446963963303057928411795040959784529426780291017) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (23478470649230166162504485702797548046468426057189130944415038385175298431631578969327100446963963303057928411795040959784529426780291017 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (23478470649230166162504485702797548046468426057189130944415038385175298431631578969327100446963963303057928411795040959784529426780291017 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G005082E2AtanDown * q11EdgeS003G005082E2AtanP6) / (13 : Rat)) = N3.frac (23478470649230166162504485702797548046468426057189130944415038385175298431631578969327100446963963303057928411795040959784529426780291017) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((269771557616701202236979906395970459615750497925823153421508347145047060984304838230201219670683440276360223962393366831685299488989 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (23478470649230166162504485702797548046468426057189130944415038385175298431631578969327100446963963303057928411795040959784529426780291017 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1059934854551578309778878459076496883061360256250162323199008782362173731481342420124281529304088623902179851169118627273500805909929276667250706161614088303 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G005082E2AtanDown * q11EdgeS003G005082E2AtanH0) - ((q11EdgeS003G005082E2AtanDown * q11EdgeS003G005082E2AtanP6) / (13 : Rat))) = N3.frac (1059934854551578309778878459076496883061360256250162323199008782362173731481342420124281529304088623902179851169118627273500805909929276667250706161614088303) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((269771557616701202236979906395970459615750497925823153421508347145047060984304838230201219670683440276360223962393366831685299488989 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (23478470649230166162504485702797548046468426057189130944415038385175298431631578969327100446963963303057928411795040959784529426780291017 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1059934854551578472484680058241548389217446176637170285225201358682851176277558429389099660510930881338985948629384317464944699649563127974039633749030836113 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G005082E2AtanDown * q11EdgeS003G005082E2AtanH0) + ((q11EdgeS003G005082E2AtanDown * q11EdgeS003G005082E2AtanP6) / (13 : Rat))) = N3.frac (1059934854551578472484680058241548389217446176637170285225201358682851176277558429389099660510930881338985948629384317464944699649563127974039633749030836113) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((61813241555 : Int) * 549755813888 - (30906620777 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS003G005082E2AtanUp - q11EdgeS003G005082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1059934854551578472484680058241548389217446176637170285225201358682851176277558429389099660510930881338985948629384317464944699649563127974039633749030836113 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1059934854568743897710386097067547418418622101471453195788719867653853462074228945743486421052717891643245591676368497654442229108587231253394314023887017873 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G005082E2AtanDown * q11EdgeS003G005082E2AtanH0) + ((q11EdgeS003G005082E2AtanDown * q11EdgeS003G005082E2AtanP6) / (13 : Rat))) + (q11EdgeS003G005082E2AtanUp - q11EdgeS003G005082E2AtanDown)) = N3.frac (1059934854568743897710386097067547418418622101471453195788719867653853462074228945743486421052717891643245591676368497654442229108587231253394314023887017873) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G005082E2AtanSeries.lo = N3.frac (1059934854551578309778878459076496883061360256250162323199008782362173731481342420124281529304088623902179851169118627273500805909929276667250706161614088303) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2563b4a0d0616440
  have hBridge52 : q11EdgeS003G005082E2AtanSeries.hi = N3.frac (1059934854568743897710386097067547418418622101471453195788719867653853462074228945743486421052717891643245591676368497654442229108587231253394314023887017873) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9b3d2d8ff01cd269
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1059934854551578309778878459076496883061360256250162323199008782362173731481342420124281529304088623902179851169118627273500805909929276667250706161614088303 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1059934854551578309778878459076496883061360256250162323199008782362173731481342420124281529304088623902179851169118627273500805909929276667250706161614088303 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G005082E2AtanDown * q11EdgeS003G005082E2AtanH0) - ((q11EdgeS003G005082E2AtanDown * q11EdgeS003G005082E2AtanP6) / (13 : Rat))) = q11EdgeS003G005082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1059934854568743897710386097067547418418622101471453195788719867653853462074228945743486421052717891643245591676368497654442229108587231253394314023887017873 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1059934854568743897710386097067547418418622101471453195788719867653853462074228945743486421052717891643245591676368497654442229108587231253394314023887017873 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G005082E2AtanDown * q11EdgeS003G005082E2AtanH0) + ((q11EdgeS003G005082E2AtanDown * q11EdgeS003G005082E2AtanP6) / (13 : Rat))) + (q11EdgeS003G005082E2AtanUp - q11EdgeS003G005082E2AtanDown)) = q11EdgeS003G005082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_9e7a4f924b031f32 : q11EdgeS003G005082E2AtanShifted.lo = N3.frac (935614322868994425434299355088514880418906564521204065145078945984584204370188293193303373566081689581584893107131097288269476678973589391894564438453771699937320790443839) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G005082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d8010647f67d9360 : q11EdgeS003G005082E2AtanShifted.hi = N3.frac (187122864574126292693945694508273689018384223782377859283700155639312489674572816942068703433053287915222723247944066052160649631268451310026513297224730584605902106148493) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G005082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082E2AtanShifted_exact : atanS q11EdgeS003G005082E2AtanReduced = q11EdgeS003G005082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G005082E2AtanReduced q11EdgeS003G005082E2AtanRatio q11EdgeS003G005082E2AtanIndex q11EdgeS003G005082E2AtanSeries q11EdgeS003G005082E2AtanShifted
    q11EdgeS003G005082E2AtanIndex_exact q11EdgeS003G005082E2AtanRatio_exact q11EdgeS003G005082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G005082E2AtanSeries.lo = N3.frac (1059934854551578309778878459076496883061360256250162323199008782362173731481342420124281529304088623902179851169118627273500805909929276667250706161614088303) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2563b4a0d0616440
  have hBridge9 : q11EdgeS003G005082E2AtanSeries.hi = N3.frac (1059934854568743897710386097067547418418622101471453195788719867653853462074228945743486421052717891643245591676368497654442229108587231253394314023887017873) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9b3d2d8ff01cd269
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1059934854551578309778878459076496883061360256250162323199008782362173731481342420124281529304088623902179851169118627273500805909929276667250706161614088303 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (935614322868994425434299355088514880418906564521204065145078945984584204370188293193303373566081689581584893107131097288269476678973589391894564438453771699937320790443839 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS003G005082E2AtanSeries.lo) = N3.frac (935614322868994425434299355088514880418906564521204065145078945984584204370188293193303373566081689581584893107131097288269476678973589391894564438453771699937320790443839) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1059934854568743897710386097067547418418622101471453195788719867653853462074228945743486421052717891643245591676368497654442229108587231253394314023887017873 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (187122864574126292693945694508273689018384223782377859283700155639312489674572816942068703433053287915222723247944066052160649631268451310026513297224730584605902106148493 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS003G005082E2AtanSeries.hi) = N3.frac (187122864574126292693945694508273689018384223782377859283700155639312489674572816942068703433053287915222723247944066052160649631268451310026513297224730584605902106148493) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G005082E2AtanShifted.lo = N3.frac (935614322868994425434299355088514880418906564521204065145078945984584204370188293193303373566081689581584893107131097288269476678973589391894564438453771699937320790443839) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9e7a4f924b031f32
  have hBridge21 : q11EdgeS003G005082E2AtanShifted.hi = N3.frac (187122864574126292693945694508273689018384223782377859283700155639312489674572816942068703433053287915222723247944066052160649631268451310026513297224730584605902106148493) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d8010647f67d9360
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (935614322868994425434299355088514880418906564521204065145078945984584204370188293193303373566081689581584893107131097288269476678973589391894564438453771699937320790443839 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (935614322868994425434299355088514880418906564521204065145078945984584204370188293193303373566081689581584893107131097288269476678973589391894564438453771699937320790443839 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS003G005082E2AtanSeries.lo) = q11EdgeS003G005082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (187122864574126292693945694508273689018384223782377859283700155639312489674572816942068703433053287915222723247944066052160649631268451310026513297224730584605902106148493 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (187122864574126292693945694508273689018384223782377859283700155639312489674572816942068703433053287915222723247944066052160649631268451310026513297224730584605902106148493 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS003G005082E2AtanSeries.hi) = q11EdgeS003G005082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G005082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_6340d39ab9ca0b61 : q11EdgeS003G005082E2AtanPositive.lo = N3.frac (378340342907819433135472484882971390496494507026507066445982030070468202566264625748571090211963493126932472699269144260589087074291414300498481135846923325147147691999603) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G005082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1d1faf8d3fd6266a : q11EdgeS003G005082E2AtanPositive.hi = N3.frac (1891701714540734203721791168328445484839492468545046686782848501177845248865387766675660386337410941540123514687334634009296448712017019385743236787030804460771726022883521) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G005082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082E2AtanPositive_exact : atanP q11EdgeS003G005082E2AtanMagnitude = q11EdgeS003G005082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G005082E2AtanMagnitude q11EdgeS003G005082E2AtanReduced q11EdgeS003G005082E2AtanShifted q11EdgeS003G005082E2AtanPositive
    q11EdgeS003G005082E2AtanReduced_exact q11EdgeS003G005082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G005082E2AtanMagnitude = N3.frac (19317684133314355489) (11055626505000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (11055626505000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11055626504999999999 rfl
  have hInt7 : (1 : Int) * 11055626505000000000 < (19317684133314355489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8262057628314355488 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G005082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G005082E2AtanShifted.lo = N3.frac (935614322868994425434299355088514880418906564521204065145078945984584204370188293193303373566081689581584893107131097288269476678973589391894564438453771699937320790443839) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9e7a4f924b031f32
  have hBridge24 : q11EdgeS003G005082E2AtanShifted.hi = N3.frac (187122864574126292693945694508273689018384223782377859283700155639312489674572816942068703433053287915222723247944066052160649631268451310026513297224730584605902106148493) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d8010647f67d9360
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) - (187122864574126292693945694508273689018384223782377859283700155639312489674572816942068703433053287915222723247944066052160649631268451310026513297224730584605902106148493 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (378340342907819433135472484882971390496494507026507066445982030070468202566264625748571090211963493126932472699269144260589087074291414300498481135846923325147147691999603 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G005082E2AtanShifted.hi) = N3.frac (378340342907819433135472484882971390496494507026507066445982030070468202566264625748571090211963493126932472699269144260589087074291414300498481135846923325147147691999603) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (935614322868994425434299355088514880418906564521204065145078945984584204370188293193303373566081689581584893107131097288269476678973589391894564438453771699937320790443839 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1891701714540734203721791168328445484839492468545046686782848501177845248865387766675660386337410941540123514687334634009296448712017019385743236787030804460771726022883521 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G005082E2AtanShifted.lo) = N3.frac (1891701714540734203721791168328445484839492468545046686782848501177845248865387766675660386337410941540123514687334634009296448712017019385743236787030804460771726022883521) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G005082E2AtanPositive.lo = N3.frac (378340342907819433135472484882971390496494507026507066445982030070468202566264625748571090211963493126932472699269144260589087074291414300498481135846923325147147691999603) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6340d39ab9ca0b61
  have hBridge46 : q11EdgeS003G005082E2AtanPositive.hi = N3.frac (1891701714540734203721791168328445484839492468545046686782848501177845248865387766675660386337410941540123514687334634009296448712017019385743236787030804460771726022883521) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1d1faf8d3fd6266a
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (378340342907819433135472484882971390496494507026507066445982030070468202566264625748571090211963493126932472699269144260589087074291414300498481135846923325147147691999603 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (378340342907819433135472484882971390496494507026507066445982030070468202566264625748571090211963493126932472699269144260589087074291414300498481135846923325147147691999603 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G005082E2AtanShifted.hi) = q11EdgeS003G005082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (1891701714540734203721791168328445484839492468545046686782848501177845248865387766675660386337410941540123514687334634009296448712017019385743236787030804460771726022883521 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1891701714540734203721791168328445484839492468545046686782848501177845248865387766675660386337410941540123514687334634009296448712017019385743236787030804460771726022883521 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G005082E2AtanShifted.lo) = q11EdgeS003G005082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G005082E2AtanValue_exact : atanI q11EdgeS003G005082E2AtanArgument = q11EdgeS003G005082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G005082E2AtanArgument q11EdgeS003G005082E2AtanMagnitude q11EdgeS003G005082E2AtanPositive q11EdgeS003G005082E2AtanValue
    q11EdgeS003G005082E2AtanMagnitude_exact q11EdgeS003G005082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G005082E2AtanArgument = N3.frac (19317684133314355489) (11055626505000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (11055626505000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11055626504999999999 rfl
  have hInt7 : (0 : Int) * 11055626505000000000 ≤ (19317684133314355489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19317684133314355489 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G005082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G005082E2AtanPositive.lo = N3.frac (378340342907819433135472484882971390496494507026507066445982030070468202566264625748571090211963493126932472699269144260589087074291414300498481135846923325147147691999603) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6340d39ab9ca0b61
  have hBridge10 : q11EdgeS003G005082E2AtanPositive.hi = N3.frac (1891701714540734203721791168328445484839492468545046686782848501177845248865387766675660386337410941540123514687334634009296448712017019385743236787030804460771726022883521) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1d1faf8d3fd6266a
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1155574645511 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (378340342907819433135472484882971390496494507026507066445982030070468202566264625748571090211963493126932472699269144260589087074291414300498481135846923325147147691999603 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 97528366806682269978692804171381670792196149317213781760590760805472876982797382622124622608907046525562011779394570408111660016305102255179049614175673553964986875772928 rfl
  have hInt13 : (378340342907819433135472484882971390496494507026507066445982030070468202566264625748571090211963493126932472699269144260589087074291414300498481135846923325147147691999603 : Int) * 1099511627776 < ((1155574645511 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 262456691622716437381522356701663260388464595223825899494963095825118790153551653815172499727080142827127662748256658592401502388747162222572863289299526446035013124227071 rfl
  have hBridge14 : (rdn q11EdgeS003G005082E2AtanPositive.lo) = N3.frac (1155574645511) 1099511627776 := root129_rdn_cert (1155574645511 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1155574645513 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (1891701714540734203721791168328445484839492468545046686782848501177845248865387766675660386337410941540123514687334634009296448712017019385743236787030804460771726022883521 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 487658906847505841565168113845516664927166952464785382452300418672130688330671827477266614176025119799422159187088878344152228479111106724979494101370416577758799956279295 rfl
  have hInt17 : (1891701714540734203721791168328445484839492468545046686782848501177845248865387766675660386337410941540123514687334634009296448712017019385743236787030804460771726022883521 : Int) * 1099511627776 ≤ (1155574645513 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1312266385299487695235907690519707990976136770240413023825468864480827647351073354709218997503910826964026213451167266658413583546150215663780070416005583422241200043720704 rfl
  have hBridge18 : (rup q11EdgeS003G005082E2AtanPositive.hi) = N3.frac (1155574645513) 1099511627776 := root129_rup_cert (1155574645513 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G005082E2AtanValue.lo = N3.frac (1155574645511) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G005082E2AtanValue.hi = N3.frac (1155574645513) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1155574645511 : Int) * 1099511627776 = (1155574645511 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G005082E2AtanPositive.lo) = q11EdgeS003G005082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1155574645513 : Int) * 1099511627776 = (1155574645513 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G005082E2AtanPositive.hi) = q11EdgeS003G005082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G005082E2 : EV := ⟨⟨((-512262694285 : Rat) / 1099511627776), ((-256131347141 : Rat) / 549755813888)⟩, ⟨((-900082496167 : Rat) / 1099511627776), ((-450041248081 : Rat) / 549755813888)⟩, ⟨((1155574645511 : Rat) / 1099511627776), ((1155574645513 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G005082E2AtU_exact : edge q11EdgeS003G005082E2U q11EdgeS003G005082Y = q11EdgeS003G005082E2 := by
  refine q11Edge082_exact q11EdgeS003G005082E2U q11EdgeS003G005082Y q11EdgeS003G005082E2LogArgument q11EdgeS003G005082E2AtanArgument q11EdgeS003G005082E2LogValue q11EdgeS003G005082E2AtanValue q11EdgeS003G005082E2
    q11EdgeS003G005082E2LogArgument_exact q11EdgeS003G005082E2AtanArgument_exact q11EdgeS003G005082E2LogValue_exact q11EdgeS003G005082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G005082E2U = N3.frac (19317684133314355489) (50466150063568805000) := rfl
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
  have hInt18 : (0 : Int) * 50466150063568805000 ≤ (19317684133314355489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19317684133314355489 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G005082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (10093230012713761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10093230012713760 rfl
  have hInt22 : (0 : Int) * 10093230012713761 ≤ (2211125301000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2211125301000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G005082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G005082E2LogValue.lo = N3.frac (-900082496167) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G005082E2LogValue.hi = N3.frac (-450041248081) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-900082496167 : Int) * (1099511627776 : Int) = (-900082496167 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082E2LogValue.lo) = N3.frac (-900082496167) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-450041248081 : Int) * (549755813888 : Int) = (-450041248081 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082E2LogValue.hi) = N3.frac (-450041248081) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G005082E2AtanValue.lo = N3.frac (1155574645511) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G005082E2AtanValue.hi = N3.frac (1155574645513) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-900082496167 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-1999594123943 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082E2LogValue.lo) - (1 : Rat)) = N3.frac (-1999594123943) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (50466150063568805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (55488118803982422661325127680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (19317684133314355489 : Int) * (-1999594123943 : Int) * (55488118803982422661325127680000 : Int) = (-38627527681162309885052628373127 : Int) * 50466150063568805000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G005082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082E2LogValue.lo) - (1 : Rat))) = N3.frac (-38627527681162309885052628373127) (55488118803982422661325127680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (10093230012713761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (173400371262445070816641024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2211125301000000 : Int) * (1155574645511 : Int) * (173400371262445070816641024 : Int) = (39923755248179346465796875 : Int) * 10093230012713761 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G005082Y * q11EdgeS003G005082E2AtanValue.lo) = N3.frac (39923755248179346465796875) (173400371262445070816641024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (55488118803982422661325127680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (173400371262445070816641024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (55488118803982422661325127680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-38627527681162309885052628373127 : Int) * 173400371262445070816641024 + (39923755248179346465796875 : Int) * 55488118803982422661325127680000) * (55488118803982422661325127680000 : Int) = (-25851926001744919015997628373127 : Int) * 55488118803982422661325127680000 * 173400371262445070816641024 := rfl
  have hBridge57 : ((q11EdgeS003G005082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS003G005082Y * q11EdgeS003G005082E2AtanValue.lo)) = N3.frac (-25851926001744919015997628373127) (55488118803982422661325127680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-450041248081 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-999797061969 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082E2LogValue.hi) - (1 : Rat)) = N3.frac (-999797061969) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (50466150063568805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (27744059401991211330662563840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (19317684133314355489 : Int) * (-999797061969 : Int) * (27744059401991211330662563840000 : Int) = (-19313763840532860732193028297841 : Int) * 50466150063568805000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS003G005082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082E2LogValue.hi) - (1 : Rat))) = N3.frac (-19313763840532860732193028297841) (27744059401991211330662563840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (10093230012713761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (173400371262445070816641024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2211125301000000 : Int) * (1155574645513 : Int) * (173400371262445070816641024 : Int) = (39923755248248444131453125 : Int) * 10093230012713761 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G005082Y * q11EdgeS003G005082E2AtanValue.hi) = N3.frac (39923755248248444131453125) (173400371262445070816641024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (27744059401991211330662563840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (173400371262445070816641024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (27744059401991211330662563840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-19313763840532860732193028297841 : Int) * 173400371262445070816641024 + (39923755248248444131453125 : Int) * 27744059401991211330662563840000) * (27744059401991211330662563840000 : Int) = (-12925963000813109671160528297841 : Int) * 27744059401991211330662563840000 * 173400371262445070816641024 := rfl
  have hBridge77 : ((q11EdgeS003G005082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS003G005082Y * q11EdgeS003G005082E2AtanValue.hi)) = N3.frac (-12925963000813109671160528297841) (27744059401991211330662563840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (55488118803982422661325127680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-512262694285 : Int) * 55488118803982422661325127680000 ≤ (-25851926001744919015997628373127 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10952296655201416636040843624448 rfl
  have hInt80 : (-25851926001744919015997628373127 : Int) * 1099511627776 < ((-512262694285 : Int)+1) * 55488118803982422661325127680000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44535822148781006025284284055551 rfl
  have hBridge81 : (rdn ((q11EdgeS003G005082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS003G005082Y * q11EdgeS003G005082E2AtanValue.lo))) = N3.frac (-512262694285) 1099511627776 := root129_rdn_cert (-512262694285 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (27744059401991211330662563840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-512262694282 : Int)-1) * 27744059401991211330662563840000 < (-12925963000813109671160528297841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15243865233922012443622070288383 rfl
  have hInt84 : (-12925963000813109671160528297841 : Int) * 1099511627776 ≤ (-512262694282 : Int) * 27744059401991211330662563840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12500194168069198887040493551616 rfl
  have hBridge85 : (rup ((q11EdgeS003G005082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS003G005082Y * q11EdgeS003G005082E2AtanValue.hi))) = N3.frac (-512262694282) 1099511627776 := root129_rup_cert (-512262694282 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G005082E2.g.lo = N3.frac (-512262694285) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-512262694285 : Int) * 1099511627776 = (-512262694285 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G005082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS003G005082Y * q11EdgeS003G005082E2AtanValue.lo))) = q11EdgeS003G005082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G005082E2.g.hi = N3.frac (-256131347141) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-512262694282 : Int) * 549755813888 = (-256131347141 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G005082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS003G005082Y * q11EdgeS003G005082E2AtanValue.hi))) = q11EdgeS003G005082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G005082E2.l.lo = N3.frac (-900082496167) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-900082496167 : Int) * 1099511627776 = (-900082496167 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082E2LogValue.lo) = q11EdgeS003G005082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G005082E2.l.hi = N3.frac (-450041248081) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-450041248081 : Int) * 549755813888 = (-450041248081 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082E2LogValue.hi) = q11EdgeS003G005082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G005082E2.a.lo = N3.frac (1155574645511) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1155574645511 : Int) * 1099511627776 = (1155574645511 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G005082E2AtanValue.lo = q11EdgeS003G005082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G005082E2.a.hi = N3.frac (1155574645513) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1155574645513 : Int) * 1099511627776 = (1155574645513 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G005082E2AtanValue.hi = q11EdgeS003G005082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G005082E2_exact : edge (q11EdgeS003G005082X - 2) q11EdgeS003G005082Y = q11EdgeS003G005082E2 := by
  rw [q11EdgeS003G005082E2U_exact]
  exact q11EdgeS003G005082E2AtU_exact

end Li2Lean.P0.Q11Data
end
