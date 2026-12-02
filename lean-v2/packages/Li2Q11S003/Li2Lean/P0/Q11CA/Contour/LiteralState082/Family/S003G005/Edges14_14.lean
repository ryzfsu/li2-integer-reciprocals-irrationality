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
def q11EdgeS003G005082E0U : Rat := ((120249984260451965489 : Rat) / 50466150063568805000)
def q11EdgeS003G005082E0LogArgument : Rat := ((14582285592057003948501830679083247009121 : Rat) / 2546832302238645700942492969128025000000)
def q11EdgeS003G005082E0AtanArgument : Rat := ((120249984260451965489 : Rat) / 11055626505000000000)
theorem q11EdgeS003G005082E0U_exact : q11EdgeS003G005082X = q11EdgeS003G005082E0U := by
  have hBridge1 : q11EdgeS003G005082X = N3.frac (120249984260451965489) (50466150063568805000) := rfl
  have hBridge2 : q11EdgeS003G005082E0U = N3.frac (120249984260451965489) (50466150063568805000) := rfl
  have hInt3 : (50466150063568805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (50466150063568805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (120249984260451965489 : Int) * 50466150063568805000 = (120249984260451965489 : Int) * 50466150063568805000 := rfl
  have hBridge6 : q11EdgeS003G005082X = q11EdgeS003G005082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS003G005082E0LogArgument_exact : q11EdgeS003G005082E0U ^ 2 + q11EdgeS003G005082Y ^ 2 = q11EdgeS003G005082E0LogArgument := by
  have hBridge1 : q11EdgeS003G005082E0U = N3.frac (120249984260451965489) (50466150063568805000) := rfl
  have hInt2 : (50466150063568805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (50466150063568805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2546832302238645700942492969128025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (120249984260451965489 : Int) * (120249984260451965489 : Int) * (2546832302238645700942492969128025000000 : Int) = (14460058714638945433476830679083247009121 : Int) * 50466150063568805000 * 50466150063568805000 := rfl
  have hBridge6 : (q11EdgeS003G005082E0U * q11EdgeS003G005082E0U) = N3.frac (14460058714638945433476830679083247009121) (2546832302238645700942492969128025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082E0U ^ 2) = (q11EdgeS003G005082E0U * q11EdgeS003G005082E0U) := pow_two q11EdgeS003G005082E0U
  have hBridge8 : (q11EdgeS003G005082E0U ^ 2) = N3.frac (14460058714638945433476830679083247009121) (2546832302238645700942492969128025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((14460058714638945433476830679083247009121 : Int) * 101873292089545828037699718765121 + (4889075096722340601000000000000 : Int) * 2546832302238645700942492969128025000000) * (2546832302238645700942492969128025000000 : Int) = (14582285592057003948501830679083247009121 : Int) * 2546832302238645700942492969128025000000 * 101873292089545828037699718765121 := rfl
  have hBridge21 : ((q11EdgeS003G005082E0U ^ 2) + (q11EdgeS003G005082Y ^ 2)) = N3.frac (14582285592057003948501830679083247009121) (2546832302238645700942492969128025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G005082E0LogArgument = N3.frac (14582285592057003948501830679083247009121) (2546832302238645700942492969128025000000) := rfl
  have hInt23 : (2546832302238645700942492969128025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2546832302238645700942492969128025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14582285592057003948501830679083247009121 : Int) * 2546832302238645700942492969128025000000 = (14582285592057003948501830679083247009121 : Int) * 2546832302238645700942492969128025000000 := rfl
  have hBridge26 : ((q11EdgeS003G005082E0U ^ 2) + (q11EdgeS003G005082Y ^ 2)) = q11EdgeS003G005082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G005082E0AtanArgument_exact : q11EdgeS003G005082E0U / q11EdgeS003G005082Y = q11EdgeS003G005082E0AtanArgument := by
  have hBridge1 : q11EdgeS003G005082E0U = N3.frac (120249984260451965489) (50466150063568805000) := rfl
  have hBridge2 : q11EdgeS003G005082Y = N3.frac (2211125301000000) (10093230012713761) := rfl
  have hInt3 : (50466150063568805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (10093230012713761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11055626505000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2211125301000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (120249984260451965489 : Int) * 10093230012713761 * (11055626505000000000 : Int) = (120249984260451965489 : Int) * 50466150063568805000 * (2211125301000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G005082E0U / q11EdgeS003G005082Y) = N3.frac (120249984260451965489) (11055626505000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G005082E0AtanArgument = N3.frac (120249984260451965489) (11055626505000000000) := rfl
  have hInt10 : (11055626505000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (11055626505000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (120249984260451965489 : Int) * 11055626505000000000 = (120249984260451965489 : Int) * 11055626505000000000 := rfl
  have hBridge13 : (q11EdgeS003G005082E0U / q11EdgeS003G005082Y) = q11EdgeS003G005082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G005082E0LogK : Int := 3
def q11EdgeS003G005082E0LogDown : Rat := ((786928165329 : Rat) / 1099511627776)
def q11EdgeS003G005082E0LogUp : Rat := ((393464082665 : Rat) / 549755813888)
def q11EdgeS003G005082E0LogY : Rat := ((-312583462447 : Rat) / 1886439793105)
theorem q11EdgeS003G005082E0LogK_exact : logRed q11EdgeS003G005082E0LogArgument = q11EdgeS003G005082E0LogK := by
  have hBridge1 : q11EdgeS003G005082E0LogArgument = N3.frac (14582285592057003948501830679083247009121) (2546832302238645700942492969128025000000) := rfl
  have hInt2 : (2546832302238645700942492969128025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-1268403450963438360705017124385198202719 : Int) * 14582285592057003948501830679083247009121 + (7262441799423344685263729746343098925336 : Int) * 2546832302238645700942492969128025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G005082E0LogArgument.num = (14582285592057003948501830679083247009121 : Int) ∧ q11EdgeS003G005082E0LogArgument.den = (2546832302238645700942492969128025000000 : Nat) := N3.canonical hInt2 (-1268403450963438360705017124385198202719) (7262441799423344685263729746343098925336) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 133 ≤ 14582285592057003948501830679083247009121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (14582285592057003948501830679083247009121 : Nat) < 2 ^ (133 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 14582285592057003948501830679083247009121 = 133 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 130 ≤ 2546832302238645700942492969128025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (2546832302238645700942492969128025000000 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 2546832302238645700942492969128025000000 = 130 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (2546832302238645700942492969128025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (20374658417909165607539943753024200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14582285592057003948501830679083247009121 : Int) * 1 * (20374658417909165607539943753024200000000 : Int) = (14582285592057003948501830679083247009121 : Int) * 2546832302238645700942492969128025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS003G005082E0LogArgument / pow2z (3 : Int)) = N3.frac (14582285592057003948501830679083247009121) (20374658417909165607539943753024200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (20374658417909165607539943753024200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20374658417909165607539943753024199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (14582285592057003948501830679083247009121 : Int) * 3 ≤ (4 : Int) * 20374658417909165607539943753024200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37751776895465650584654282974847058972637 rfl
  have hBridge42 : (q11EdgeS003G005082E0LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (20374658417909165607539943753024200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20374658417909165607539943753024199999999 rfl
  have hInt45 : (2 : Int) * 20374658417909165607539943753024200000000 ≤ (14582285592057003948501830679083247009121 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2997539940352680630425604531201341027363 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G005082E0LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (133 : Int) - 130 = 3 := rfl
  have he : (Nat.log2 q11EdgeS003G005082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G005082E0LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 14582285592057003948501830679083247009121 : Int) - (Nat.log2 2546832302238645700942492969128025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G005082E0LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS003G005082E0LogDown_exact : rdn (q11EdgeS003G005082E0LogArgument / pow2z q11EdgeS003G005082E0LogK) = q11EdgeS003G005082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G005082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G005082E0LogK]
  have hBridge8 : pow2z q11EdgeS003G005082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082E0LogArgument = N3.frac (14582285592057003948501830679083247009121) (2546832302238645700942492969128025000000) := rfl
  have hInt10 : (2546832302238645700942492969128025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (20374658417909165607539943753024200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14582285592057003948501830679083247009121 : Int) * 1 * (20374658417909165607539943753024200000000 : Int) = (14582285592057003948501830679083247009121 : Int) * 2546832302238645700942492969128025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G005082E0LogArgument / pow2z q11EdgeS003G005082E0LogK) = N3.frac (14582285592057003948501830679083247009121) (20374658417909165607539943753024200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (20374658417909165607539943753024200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (786928165329 : Int) * 20374658417909165607539943753024200000000 ≤ (14582285592057003948501830679083247009121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6782859884273539823567993072152428944896 rfl
  have hInt18 : (14582285592057003948501830679083247009121 : Int) * 1099511627776 < ((786928165329 : Int)+1) * 20374658417909165607539943753024200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13591798533635625783971950680871771055103 rfl
  have hBridge19 : (rdn (q11EdgeS003G005082E0LogArgument / pow2z q11EdgeS003G005082E0LogK)) = N3.frac (786928165329) 1099511627776 := root129_rdn_cert (786928165329 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G005082E0LogDown = N3.frac (786928165329) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (786928165329 : Int) * 1099511627776 = (786928165329 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G005082E0LogArgument / pow2z q11EdgeS003G005082E0LogK)) = q11EdgeS003G005082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G005082E0LogUp_exact : rup (q11EdgeS003G005082E0LogArgument / pow2z q11EdgeS003G005082E0LogK) = q11EdgeS003G005082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G005082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G005082E0LogK]
  have hBridge8 : pow2z q11EdgeS003G005082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082E0LogArgument = N3.frac (14582285592057003948501830679083247009121) (2546832302238645700942492969128025000000) := rfl
  have hInt10 : (2546832302238645700942492969128025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (20374658417909165607539943753024200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14582285592057003948501830679083247009121 : Int) * 1 * (20374658417909165607539943753024200000000 : Int) = (14582285592057003948501830679083247009121 : Int) * 2546832302238645700942492969128025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G005082E0LogArgument / pow2z q11EdgeS003G005082E0LogK) = N3.frac (14582285592057003948501830679083247009121) (20374658417909165607539943753024200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (20374658417909165607539943753024200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((786928165330 : Int)-1) * 20374658417909165607539943753024200000000 < (14582285592057003948501830679083247009121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6782859884273539823567993072152428944895 rfl
  have hInt18 : (14582285592057003948501830679083247009121 : Int) * 1099511627776 ≤ (786928165330 : Int) * 20374658417909165607539943753024200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13591798533635625783971950680871771055104 rfl
  have hBridge19 : (rup (q11EdgeS003G005082E0LogArgument / pow2z q11EdgeS003G005082E0LogK)) = N3.frac (786928165330) 1099511627776 := root129_rup_cert (786928165330 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G005082E0LogUp = N3.frac (393464082665) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (786928165330 : Int) * 549755813888 = (393464082665 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G005082E0LogArgument / pow2z q11EdgeS003G005082E0LogK)) = q11EdgeS003G005082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G005082E0LogY_exact : logCoordinate q11EdgeS003G005082E0LogDown = q11EdgeS003G005082E0LogY := by
  have hBridge1 : q11EdgeS003G005082E0LogDown = N3.frac (786928165329) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((786928165329 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-312583462447 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G005082E0LogDown - (1 : Rat)) = N3.frac (-312583462447) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((786928165329 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1886439793105 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G005082E0LogDown + (1 : Rat)) = N3.frac (1886439793105) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1886439793105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1886439793105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-312583462447 : Int) * 1099511627776 * (1886439793105 : Int) = (-312583462447 : Int) * 1099511627776 * (1886439793105 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G005082E0LogDown - (1 : Rat)) / (q11EdgeS003G005082E0LogDown + (1 : Rat))) = N3.frac (-312583462447) (1886439793105) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G005082E0LogDown = ((q11EdgeS003G005082E0LogDown - (1 : Rat)) / (q11EdgeS003G005082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G005082E0LogDown = N3.frac (-312583462447) (1886439793105) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G005082E0LogY = N3.frac (-312583462447) (1886439793105) := rfl
  have hInt23 : (1886439793105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1886439793105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-312583462447 : Int) * 1886439793105 = (-312583462447 : Int) * 1886439793105 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G005082E0LogDown = q11EdgeS003G005082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G005082E0LogH0 : Rat := ((57027919888578474365959300589047736848314436435048360844364906925827392255723751656919711911176264118001578506948383209607716 : Rat) / 56502112355175151837071986135659827883510265523735788763792003307440941192220613115717434876136817817642736066286874013671875)
def q11EdgeS003G005082E0LogH1 : Rat := ((5381394234467454820278243042004236176994149162934814201276214365784542926520397288509254245275814849 : Rat) / 15877378076385504630477234469063527181524529129696420149268655120852672621384182744794211506226171875)
def q11EdgeS003G005082E0LogH2 : Rat := ((910206866166780723055090229056789287498167719525461721014741262763299355936 : Rat) / 4461623186684231813176241198594557189148622878904401213897585659113974671875)
def q11EdgeS003G005082E0LogH3 : Rat := ((183016250265516623819699219510491021291538054043929 : Rat) / 1253738581029619969641968316294359161267432847011875)
def q11EdgeS003G005082E0LogH4 : Rat := ((40024581812068582794001556 : Rat) / 352306854207993485348561475)
def q11EdgeS003G005082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G005082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G005082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G005082E0LogP1 : Rat := ((97708420995355059227809 : Rat) / 3558655093010035205541025)
def q11EdgeS003G005082E0LogP2 : Rat := ((9546935533405541343042968833955162323358940481 : Rat) / 12664026071006262319615841578730900618862958050625)
def q11EdgeS003G005082E0LogP3 : Rat := ((932815996313503247170353388236057712532808652088556874365320251036129 : Rat) / 45066900875598301143194355541359163526753766453579810241389754132464390625)
def q11EdgeS003G005082E0LogP4 : Rat := ((91143978079001348205159386794313327153577096964069459044076551655134506522430232994900511361 : Rat) / 160377556327126309398759944131954820015399284138347678275440960816693662842264472169638500062890625)
def q11EdgeS003G005082E0LogP5 : Rat := ((8905534181334476610078471637866403861445832852206781768700752390474176588371342174737563204666613753193615891638049 : Rat) / 570728407628031836738100870057169978621315813371068573371636397044857991840612253694115503799361796137805414810978525390625)
def q11EdgeS003G005082E0LogP6 : Rat := ((870145682978353703615179041025141406187478838551170541089089252698091342161518994589278914043494079156774106590984576418592311698063304641 : Rat) / 2031025554531002922252836368341828443600379723292381586721735848219778329463543366701975368052759406904592684196527163038171851004127283652587890625)
theorem q11EdgeS003G005082E0LogH6_exact : hsum (q11EdgeS003G005082E0LogY ^ 2) 6 0 = q11EdgeS003G005082E0LogH6 := by
  have hBridge1 : q11EdgeS003G005082E0LogY = N3.frac (-312583462447) (1886439793105) := rfl
  have hInt2 : (1886439793105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1886439793105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3558655093010035205541025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-312583462447 : Int) * (-312583462447 : Int) * (3558655093010035205541025 : Int) = (97708420995355059227809 : Int) * 1886439793105 * 1886439793105 := rfl
  have hBridge6 : (q11EdgeS003G005082E0LogY * q11EdgeS003G005082E0LogY) = N3.frac (97708420995355059227809) (3558655093010035205541025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082E0LogY ^ 2) = (q11EdgeS003G005082E0LogY * q11EdgeS003G005082E0LogY) := pow_two q11EdgeS003G005082E0LogY
  have hBridge8 : (q11EdgeS003G005082E0LogY ^ 2) = N3.frac (97708420995355059227809) (3558655093010035205541025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G005082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G005082E0LogH5_exact : hsum (q11EdgeS003G005082E0LogY ^ 2) 5 1 = q11EdgeS003G005082E0LogH5 := by
  have hBridge1 : q11EdgeS003G005082E0LogY = N3.frac (-312583462447) (1886439793105) := rfl
  have hInt2 : (1886439793105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1886439793105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3558655093010035205541025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-312583462447 : Int) * (-312583462447 : Int) * (3558655093010035205541025 : Int) = (97708420995355059227809 : Int) * 1886439793105 * 1886439793105 := rfl
  have hBridge6 : (q11EdgeS003G005082E0LogY * q11EdgeS003G005082E0LogY) = N3.frac (97708420995355059227809) (3558655093010035205541025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082E0LogY ^ 2) = (q11EdgeS003G005082E0LogY * q11EdgeS003G005082E0LogY) := pow_two q11EdgeS003G005082E0LogY
  have hBridge8 : (q11EdgeS003G005082E0LogY ^ 2) = N3.frac (97708420995355059227809) (3558655093010035205541025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G005082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3558655093010035205541025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (97708420995355059227809 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3558655093010035205541025 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G005082E0LogY ^ 2) * q11EdgeS003G005082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G005082E0LogY ^ 2) * q11EdgeS003G005082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G005082E0LogY ^ 2) * q11EdgeS003G005082E0LogH6)) = q11EdgeS003G005082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G005082E0LogY ^ 2) 5 0 q11EdgeS003G005082E0LogH6 q11EdgeS003G005082E0LogH5 q11EdgeS003G005082E0LogH6_exact hBridge32
theorem q11EdgeS003G005082E0LogH4_exact : hsum (q11EdgeS003G005082E0LogY ^ 2) 4 2 = q11EdgeS003G005082E0LogH4 := by
  have hBridge1 : q11EdgeS003G005082E0LogY = N3.frac (-312583462447) (1886439793105) := rfl
  have hInt2 : (1886439793105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1886439793105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3558655093010035205541025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-312583462447 : Int) * (-312583462447 : Int) * (3558655093010035205541025 : Int) = (97708420995355059227809 : Int) * 1886439793105 * 1886439793105 := rfl
  have hBridge6 : (q11EdgeS003G005082E0LogY * q11EdgeS003G005082E0LogY) = N3.frac (97708420995355059227809) (3558655093010035205541025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082E0LogY ^ 2) = (q11EdgeS003G005082E0LogY * q11EdgeS003G005082E0LogY) := pow_two q11EdgeS003G005082E0LogY
  have hBridge8 : (q11EdgeS003G005082E0LogY ^ 2) = N3.frac (97708420995355059227809) (3558655093010035205541025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082E0LogH4 = N3.frac (40024581812068582794001556) (352306854207993485348561475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G005082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3558655093010035205541025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39145206023110387260951275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (97708420995355059227809 : Int) * (1 : Int) * (39145206023110387260951275 : Int) = (97708420995355059227809 : Int) * 3558655093010035205541025 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G005082E0LogY ^ 2) * q11EdgeS003G005082E0LogH5) = N3.frac (97708420995355059227809) (39145206023110387260951275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39145206023110387260951275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (352306854207993485348561475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39145206023110387260951275 + (97708420995355059227809 : Int) * 9) * (352306854207993485348561475 : Int) = (40024581812068582794001556 : Int) * 9 * 39145206023110387260951275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G005082E0LogY ^ 2) * q11EdgeS003G005082E0LogH5)) = N3.frac (40024581812068582794001556) (352306854207993485348561475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (352306854207993485348561475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (352306854207993485348561475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40024581812068582794001556 : Int) * 352306854207993485348561475 = (40024581812068582794001556 : Int) * 352306854207993485348561475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G005082E0LogY ^ 2) * q11EdgeS003G005082E0LogH5)) = q11EdgeS003G005082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G005082E0LogY ^ 2) 4 1 q11EdgeS003G005082E0LogH5 q11EdgeS003G005082E0LogH4 q11EdgeS003G005082E0LogH5_exact hBridge32
theorem q11EdgeS003G005082E0LogH3_exact : hsum (q11EdgeS003G005082E0LogY ^ 2) 3 3 = q11EdgeS003G005082E0LogH3 := by
  have hBridge1 : q11EdgeS003G005082E0LogY = N3.frac (-312583462447) (1886439793105) := rfl
  have hInt2 : (1886439793105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1886439793105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3558655093010035205541025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-312583462447 : Int) * (-312583462447 : Int) * (3558655093010035205541025 : Int) = (97708420995355059227809 : Int) * 1886439793105 * 1886439793105 := rfl
  have hBridge6 : (q11EdgeS003G005082E0LogY * q11EdgeS003G005082E0LogY) = N3.frac (97708420995355059227809) (3558655093010035205541025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082E0LogY ^ 2) = (q11EdgeS003G005082E0LogY * q11EdgeS003G005082E0LogY) := pow_two q11EdgeS003G005082E0LogY
  have hBridge8 : (q11EdgeS003G005082E0LogY ^ 2) = N3.frac (97708420995355059227809) (3558655093010035205541025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082E0LogH3 = N3.frac (183016250265516623819699219510491021291538054043929) (1253738581029619969641968316294359161267432847011875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G005082E0LogH4 = N3.frac (40024581812068582794001556) (352306854207993485348561475) := rfl
  have hInt19 : (3558655093010035205541025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (352306854207993485348561475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1253738581029619969641968316294359161267432847011875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (97708420995355059227809 : Int) * (40024581812068582794001556 : Int) * (1253738581029619969641968316294359161267432847011875 : Int) = (3910738689856628156560888611296855396190504470804 : Int) * 3558655093010035205541025 * 352306854207993485348561475 := rfl
  have hBridge23 : ((q11EdgeS003G005082E0LogY ^ 2) * q11EdgeS003G005082E0LogH4) = N3.frac (3910738689856628156560888611296855396190504470804) (1253738581029619969641968316294359161267432847011875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1253738581029619969641968316294359161267432847011875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1253738581029619969641968316294359161267432847011875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1253738581029619969641968316294359161267432847011875 + (3910738689856628156560888611296855396190504470804 : Int) * 7) * (1253738581029619969641968316294359161267432847011875 : Int) = (183016250265516623819699219510491021291538054043929 : Int) * 7 * 1253738581029619969641968316294359161267432847011875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G005082E0LogY ^ 2) * q11EdgeS003G005082E0LogH4)) = N3.frac (183016250265516623819699219510491021291538054043929) (1253738581029619969641968316294359161267432847011875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1253738581029619969641968316294359161267432847011875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1253738581029619969641968316294359161267432847011875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (183016250265516623819699219510491021291538054043929 : Int) * 1253738581029619969641968316294359161267432847011875 = (183016250265516623819699219510491021291538054043929 : Int) * 1253738581029619969641968316294359161267432847011875 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G005082E0LogY ^ 2) * q11EdgeS003G005082E0LogH4)) = q11EdgeS003G005082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G005082E0LogY ^ 2) 3 2 q11EdgeS003G005082E0LogH4 q11EdgeS003G005082E0LogH3 q11EdgeS003G005082E0LogH4_exact hBridge32
theorem q11EdgeS003G005082E0LogH2_exact : hsum (q11EdgeS003G005082E0LogY ^ 2) 2 4 = q11EdgeS003G005082E0LogH2 := by
  have hBridge1 : q11EdgeS003G005082E0LogY = N3.frac (-312583462447) (1886439793105) := rfl
  have hInt2 : (1886439793105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1886439793105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3558655093010035205541025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-312583462447 : Int) * (-312583462447 : Int) * (3558655093010035205541025 : Int) = (97708420995355059227809 : Int) * 1886439793105 * 1886439793105 := rfl
  have hBridge6 : (q11EdgeS003G005082E0LogY * q11EdgeS003G005082E0LogY) = N3.frac (97708420995355059227809) (3558655093010035205541025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082E0LogY ^ 2) = (q11EdgeS003G005082E0LogY * q11EdgeS003G005082E0LogY) := pow_two q11EdgeS003G005082E0LogY
  have hBridge8 : (q11EdgeS003G005082E0LogY ^ 2) = N3.frac (97708420995355059227809) (3558655093010035205541025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082E0LogH2 = N3.frac (910206866166780723055090229056789287498167719525461721014741262763299355936) (4461623186684231813176241198594557189148622878904401213897585659113974671875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G005082E0LogH3 = N3.frac (183016250265516623819699219510491021291538054043929) (1253738581029619969641968316294359161267432847011875) := rfl
  have hInt19 : (3558655093010035205541025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1253738581029619969641968316294359161267432847011875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4461623186684231813176241198594557189148622878904401213897585659113974671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (97708420995355059227809 : Int) * (183016250265516623819699219510491021291538054043929 : Int) * (4461623186684231813176241198594557189148622878904401213897585659113974671875 : Int) = (17882228829934360419841989337877849668443143744581478235224130940504421561 : Int) * 3558655093010035205541025 * 1253738581029619969641968316294359161267432847011875 := rfl
  have hBridge23 : ((q11EdgeS003G005082E0LogY ^ 2) * q11EdgeS003G005082E0LogH3) = N3.frac (17882228829934360419841989337877849668443143744581478235224130940504421561) (4461623186684231813176241198594557189148622878904401213897585659113974671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4461623186684231813176241198594557189148622878904401213897585659113974671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4461623186684231813176241198594557189148622878904401213897585659113974671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4461623186684231813176241198594557189148622878904401213897585659113974671875 + (17882228829934360419841989337877849668443143744581478235224130940504421561 : Int) * 5) * (4461623186684231813176241198594557189148622878904401213897585659113974671875 : Int) = (910206866166780723055090229056789287498167719525461721014741262763299355936 : Int) * 5 * 4461623186684231813176241198594557189148622878904401213897585659113974671875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G005082E0LogY ^ 2) * q11EdgeS003G005082E0LogH3)) = N3.frac (910206866166780723055090229056789287498167719525461721014741262763299355936) (4461623186684231813176241198594557189148622878904401213897585659113974671875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4461623186684231813176241198594557189148622878904401213897585659113974671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4461623186684231813176241198594557189148622878904401213897585659113974671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (910206866166780723055090229056789287498167719525461721014741262763299355936 : Int) * 4461623186684231813176241198594557189148622878904401213897585659113974671875 = (910206866166780723055090229056789287498167719525461721014741262763299355936 : Int) * 4461623186684231813176241198594557189148622878904401213897585659113974671875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G005082E0LogY ^ 2) * q11EdgeS003G005082E0LogH3)) = q11EdgeS003G005082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G005082E0LogY ^ 2) 2 3 q11EdgeS003G005082E0LogH3 q11EdgeS003G005082E0LogH2 q11EdgeS003G005082E0LogH3_exact hBridge32
theorem q11EdgeS003G005082E0LogH1_exact : hsum (q11EdgeS003G005082E0LogY ^ 2) 1 5 = q11EdgeS003G005082E0LogH1 := by
  have hBridge1 : q11EdgeS003G005082E0LogY = N3.frac (-312583462447) (1886439793105) := rfl
  have hInt2 : (1886439793105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1886439793105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3558655093010035205541025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-312583462447 : Int) * (-312583462447 : Int) * (3558655093010035205541025 : Int) = (97708420995355059227809 : Int) * 1886439793105 * 1886439793105 := rfl
  have hBridge6 : (q11EdgeS003G005082E0LogY * q11EdgeS003G005082E0LogY) = N3.frac (97708420995355059227809) (3558655093010035205541025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082E0LogY ^ 2) = (q11EdgeS003G005082E0LogY * q11EdgeS003G005082E0LogY) := pow_two q11EdgeS003G005082E0LogY
  have hBridge8 : (q11EdgeS003G005082E0LogY ^ 2) = N3.frac (97708420995355059227809) (3558655093010035205541025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082E0LogH1 = N3.frac (5381394234467454820278243042004236176994149162934814201276214365784542926520397288509254245275814849) (15877378076385504630477234469063527181524529129696420149268655120852672621384182744794211506226171875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G005082E0LogH2 = N3.frac (910206866166780723055090229056789287498167719525461721014741262763299355936) (4461623186684231813176241198594557189148622878904401213897585659113974671875) := rfl
  have hInt19 : (3558655093010035205541025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4461623186684231813176241198594557189148622878904401213897585659113974671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15877378076385504630477234469063527181524529129696420149268655120852672621384182744794211506226171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (97708420995355059227809 : Int) * (910206866166780723055090229056789287498167719525461721014741262763299355936 : Int) * (15877378076385504630477234469063527181524529129696420149268655120852672621384182744794211506226171875 : Int) = (88934875672286610119164885649727116485972786369340818186662658833652052725669706911183743200424224 : Int) * 3558655093010035205541025 * 4461623186684231813176241198594557189148622878904401213897585659113974671875 := rfl
  have hBridge23 : ((q11EdgeS003G005082E0LogY ^ 2) * q11EdgeS003G005082E0LogH2) = N3.frac (88934875672286610119164885649727116485972786369340818186662658833652052725669706911183743200424224) (15877378076385504630477234469063527181524529129696420149268655120852672621384182744794211506226171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15877378076385504630477234469063527181524529129696420149268655120852672621384182744794211506226171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (15877378076385504630477234469063527181524529129696420149268655120852672621384182744794211506226171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15877378076385504630477234469063527181524529129696420149268655120852672621384182744794211506226171875 + (88934875672286610119164885649727116485972786369340818186662658833652052725669706911183743200424224 : Int) * 3) * (15877378076385504630477234469063527181524529129696420149268655120852672621384182744794211506226171875 : Int) = (5381394234467454820278243042004236176994149162934814201276214365784542926520397288509254245275814849 : Int) * 3 * 15877378076385504630477234469063527181524529129696420149268655120852672621384182744794211506226171875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G005082E0LogY ^ 2) * q11EdgeS003G005082E0LogH2)) = N3.frac (5381394234467454820278243042004236176994149162934814201276214365784542926520397288509254245275814849) (15877378076385504630477234469063527181524529129696420149268655120852672621384182744794211506226171875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15877378076385504630477234469063527181524529129696420149268655120852672621384182744794211506226171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15877378076385504630477234469063527181524529129696420149268655120852672621384182744794211506226171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5381394234467454820278243042004236176994149162934814201276214365784542926520397288509254245275814849 : Int) * 15877378076385504630477234469063527181524529129696420149268655120852672621384182744794211506226171875 = (5381394234467454820278243042004236176994149162934814201276214365784542926520397288509254245275814849 : Int) * 15877378076385504630477234469063527181524529129696420149268655120852672621384182744794211506226171875 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G005082E0LogY ^ 2) * q11EdgeS003G005082E0LogH2)) = q11EdgeS003G005082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G005082E0LogY ^ 2) 1 4 q11EdgeS003G005082E0LogH2 q11EdgeS003G005082E0LogH1 q11EdgeS003G005082E0LogH2_exact hBridge32
theorem q11EdgeS003G005082E0LogH0_exact : hsum (q11EdgeS003G005082E0LogY ^ 2) 0 6 = q11EdgeS003G005082E0LogH0 := by
  have hBridge1 : q11EdgeS003G005082E0LogY = N3.frac (-312583462447) (1886439793105) := rfl
  have hInt2 : (1886439793105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1886439793105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3558655093010035205541025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-312583462447 : Int) * (-312583462447 : Int) * (3558655093010035205541025 : Int) = (97708420995355059227809 : Int) * 1886439793105 * 1886439793105 := rfl
  have hBridge6 : (q11EdgeS003G005082E0LogY * q11EdgeS003G005082E0LogY) = N3.frac (97708420995355059227809) (3558655093010035205541025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082E0LogY ^ 2) = (q11EdgeS003G005082E0LogY * q11EdgeS003G005082E0LogY) := pow_two q11EdgeS003G005082E0LogY
  have hBridge8 : (q11EdgeS003G005082E0LogY ^ 2) = N3.frac (97708420995355059227809) (3558655093010035205541025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082E0LogH0 = N3.frac (57027919888578474365959300589047736848314436435048360844364906925827392255723751656919711911176264118001578506948383209607716) (56502112355175151837071986135659827883510265523735788763792003307440941192220613115717434876136817817642736066286874013671875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G005082E0LogH1 = N3.frac (5381394234467454820278243042004236176994149162934814201276214365784542926520397288509254245275814849) (15877378076385504630477234469063527181524529129696420149268655120852672621384182744794211506226171875) := rfl
  have hInt19 : (3558655093010035205541025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15877378076385504630477234469063527181524529129696420149268655120852672621384182744794211506226171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (56502112355175151837071986135659827883510265523735788763792003307440941192220613115717434876136817817642736066286874013671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (97708420995355059227809 : Int) * (5381394234467454820278243042004236176994149162934814201276214365784542926520397288509254245275814849 : Int) * (56502112355175151837071986135659827883510265523735788763792003307440941192220613115717434876136817817642736066286874013671875 : Int) = (525807533403322528887314453387908964804170911312572080572903618386451063503138541202277035039446300358842440661509195935841 : Int) * 3558655093010035205541025 * 15877378076385504630477234469063527181524529129696420149268655120852672621384182744794211506226171875 := rfl
  have hBridge23 : ((q11EdgeS003G005082E0LogY ^ 2) * q11EdgeS003G005082E0LogH1) = N3.frac (525807533403322528887314453387908964804170911312572080572903618386451063503138541202277035039446300358842440661509195935841) (56502112355175151837071986135659827883510265523735788763792003307440941192220613115717434876136817817642736066286874013671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (56502112355175151837071986135659827883510265523735788763792003307440941192220613115717434876136817817642736066286874013671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (56502112355175151837071986135659827883510265523735788763792003307440941192220613115717434876136817817642736066286874013671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 56502112355175151837071986135659827883510265523735788763792003307440941192220613115717434876136817817642736066286874013671875 + (525807533403322528887314453387908964804170911312572080572903618386451063503138541202277035039446300358842440661509195935841 : Int) * 1) * (56502112355175151837071986135659827883510265523735788763792003307440941192220613115717434876136817817642736066286874013671875 : Int) = (57027919888578474365959300589047736848314436435048360844364906925827392255723751656919711911176264118001578506948383209607716 : Int) * 1 * 56502112355175151837071986135659827883510265523735788763792003307440941192220613115717434876136817817642736066286874013671875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G005082E0LogY ^ 2) * q11EdgeS003G005082E0LogH1)) = N3.frac (57027919888578474365959300589047736848314436435048360844364906925827392255723751656919711911176264118001578506948383209607716) (56502112355175151837071986135659827883510265523735788763792003307440941192220613115717434876136817817642736066286874013671875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (56502112355175151837071986135659827883510265523735788763792003307440941192220613115717434876136817817642736066286874013671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (56502112355175151837071986135659827883510265523735788763792003307440941192220613115717434876136817817642736066286874013671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (57027919888578474365959300589047736848314436435048360844364906925827392255723751656919711911176264118001578506948383209607716 : Int) * 56502112355175151837071986135659827883510265523735788763792003307440941192220613115717434876136817817642736066286874013671875 = (57027919888578474365959300589047736848314436435048360844364906925827392255723751656919711911176264118001578506948383209607716 : Int) * 56502112355175151837071986135659827883510265523735788763792003307440941192220613115717434876136817817642736066286874013671875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G005082E0LogY ^ 2) * q11EdgeS003G005082E0LogH1)) = q11EdgeS003G005082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G005082E0LogY ^ 2) 0 5 q11EdgeS003G005082E0LogH1 q11EdgeS003G005082E0LogH0 q11EdgeS003G005082E0LogH1_exact hBridge32
theorem q11EdgeS003G005082E0LogP0_exact : (q11EdgeS003G005082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G005082E0LogP0 := by
  have hBridge1 : q11EdgeS003G005082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G005082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G005082E0LogP1_exact : (q11EdgeS003G005082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G005082E0LogP1 := by
  have hBridge1 : q11EdgeS003G005082E0LogP1 = N3.frac (97708420995355059227809) (3558655093010035205541025) := rfl
  have hBridge2 : q11EdgeS003G005082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G005082E0LogY = N3.frac (-312583462447) (1886439793105) := rfl
  have hInt4 : (1886439793105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1886439793105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3558655093010035205541025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-312583462447 : Int) * (-312583462447 : Int) * (3558655093010035205541025 : Int) = (97708420995355059227809 : Int) * 1886439793105 * 1886439793105 := rfl
  have hBridge8 : (q11EdgeS003G005082E0LogY * q11EdgeS003G005082E0LogY) = N3.frac (97708420995355059227809) (3558655093010035205541025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082E0LogY ^ 2) = (q11EdgeS003G005082E0LogY * q11EdgeS003G005082E0LogY) := pow_two q11EdgeS003G005082E0LogY
  have hBridge10 : (q11EdgeS003G005082E0LogY ^ 2) = N3.frac (97708420995355059227809) (3558655093010035205541025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3558655093010035205541025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3558655093010035205541025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (97708420995355059227809 : Int) * (3558655093010035205541025 : Int) = (97708420995355059227809 : Int) * 1 * 3558655093010035205541025 := rfl
  have hBridge15 : (q11EdgeS003G005082E0LogP0 * (q11EdgeS003G005082E0LogY ^ 2)) = N3.frac (97708420995355059227809) (3558655093010035205541025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3558655093010035205541025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3558655093010035205541025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (97708420995355059227809 : Int) * 3558655093010035205541025 = (97708420995355059227809 : Int) * 3558655093010035205541025 := rfl
  have hBridge19 : (q11EdgeS003G005082E0LogP0 * (q11EdgeS003G005082E0LogY ^ 2)) = q11EdgeS003G005082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082E0LogY ^ 2) 0 q11EdgeS003G005082E0LogP0 q11EdgeS003G005082E0LogP1 q11EdgeS003G005082E0LogP0_exact hBridge19
theorem q11EdgeS003G005082E0LogP2_exact : (q11EdgeS003G005082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G005082E0LogP2 := by
  have hBridge1 : q11EdgeS003G005082E0LogP2 = N3.frac (9546935533405541343042968833955162323358940481) (12664026071006262319615841578730900618862958050625) := rfl
  have hBridge2 : q11EdgeS003G005082E0LogP1 = N3.frac (97708420995355059227809) (3558655093010035205541025) := rfl
  have hBridge3 : q11EdgeS003G005082E0LogY = N3.frac (-312583462447) (1886439793105) := rfl
  have hInt4 : (1886439793105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1886439793105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3558655093010035205541025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-312583462447 : Int) * (-312583462447 : Int) * (3558655093010035205541025 : Int) = (97708420995355059227809 : Int) * 1886439793105 * 1886439793105 := rfl
  have hBridge8 : (q11EdgeS003G005082E0LogY * q11EdgeS003G005082E0LogY) = N3.frac (97708420995355059227809) (3558655093010035205541025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082E0LogY ^ 2) = (q11EdgeS003G005082E0LogY * q11EdgeS003G005082E0LogY) := pow_two q11EdgeS003G005082E0LogY
  have hBridge10 : (q11EdgeS003G005082E0LogY ^ 2) = N3.frac (97708420995355059227809) (3558655093010035205541025) := hBridge9.trans hBridge8
  have hInt11 : (3558655093010035205541025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3558655093010035205541025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12664026071006262319615841578730900618862958050625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (97708420995355059227809 : Int) * (97708420995355059227809 : Int) * (12664026071006262319615841578730900618862958050625 : Int) = (9546935533405541343042968833955162323358940481 : Int) * 3558655093010035205541025 * 3558655093010035205541025 := rfl
  have hBridge15 : (q11EdgeS003G005082E0LogP1 * (q11EdgeS003G005082E0LogY ^ 2)) = N3.frac (9546935533405541343042968833955162323358940481) (12664026071006262319615841578730900618862958050625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12664026071006262319615841578730900618862958050625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12664026071006262319615841578730900618862958050625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9546935533405541343042968833955162323358940481 : Int) * 12664026071006262319615841578730900618862958050625 = (9546935533405541343042968833955162323358940481 : Int) * 12664026071006262319615841578730900618862958050625 := rfl
  have hBridge19 : (q11EdgeS003G005082E0LogP1 * (q11EdgeS003G005082E0LogY ^ 2)) = q11EdgeS003G005082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082E0LogY ^ 2) 1 q11EdgeS003G005082E0LogP1 q11EdgeS003G005082E0LogP2 q11EdgeS003G005082E0LogP1_exact hBridge19
theorem q11EdgeS003G005082E0LogP3_exact : (q11EdgeS003G005082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G005082E0LogP3 := by
  have hBridge1 : q11EdgeS003G005082E0LogP3 = N3.frac (932815996313503247170353388236057712532808652088556874365320251036129) (45066900875598301143194355541359163526753766453579810241389754132464390625) := rfl
  have hBridge2 : q11EdgeS003G005082E0LogP2 = N3.frac (9546935533405541343042968833955162323358940481) (12664026071006262319615841578730900618862958050625) := rfl
  have hBridge3 : q11EdgeS003G005082E0LogY = N3.frac (-312583462447) (1886439793105) := rfl
  have hInt4 : (1886439793105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1886439793105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3558655093010035205541025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-312583462447 : Int) * (-312583462447 : Int) * (3558655093010035205541025 : Int) = (97708420995355059227809 : Int) * 1886439793105 * 1886439793105 := rfl
  have hBridge8 : (q11EdgeS003G005082E0LogY * q11EdgeS003G005082E0LogY) = N3.frac (97708420995355059227809) (3558655093010035205541025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082E0LogY ^ 2) = (q11EdgeS003G005082E0LogY * q11EdgeS003G005082E0LogY) := pow_two q11EdgeS003G005082E0LogY
  have hBridge10 : (q11EdgeS003G005082E0LogY ^ 2) = N3.frac (97708420995355059227809) (3558655093010035205541025) := hBridge9.trans hBridge8
  have hInt11 : (12664026071006262319615841578730900618862958050625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3558655093010035205541025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (45066900875598301143194355541359163526753766453579810241389754132464390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9546935533405541343042968833955162323358940481 : Int) * (97708420995355059227809 : Int) * (45066900875598301143194355541359163526753766453579810241389754132464390625 : Int) = (932815996313503247170353388236057712532808652088556874365320251036129 : Int) * 12664026071006262319615841578730900618862958050625 * 3558655093010035205541025 := rfl
  have hBridge15 : (q11EdgeS003G005082E0LogP2 * (q11EdgeS003G005082E0LogY ^ 2)) = N3.frac (932815996313503247170353388236057712532808652088556874365320251036129) (45066900875598301143194355541359163526753766453579810241389754132464390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (45066900875598301143194355541359163526753766453579810241389754132464390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (45066900875598301143194355541359163526753766453579810241389754132464390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (932815996313503247170353388236057712532808652088556874365320251036129 : Int) * 45066900875598301143194355541359163526753766453579810241389754132464390625 = (932815996313503247170353388236057712532808652088556874365320251036129 : Int) * 45066900875598301143194355541359163526753766453579810241389754132464390625 := rfl
  have hBridge19 : (q11EdgeS003G005082E0LogP2 * (q11EdgeS003G005082E0LogY ^ 2)) = q11EdgeS003G005082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082E0LogY ^ 2) 2 q11EdgeS003G005082E0LogP2 q11EdgeS003G005082E0LogP3 q11EdgeS003G005082E0LogP2_exact hBridge19
theorem q11EdgeS003G005082E0LogP4_exact : (q11EdgeS003G005082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G005082E0LogP4 := by
  have hBridge1 : q11EdgeS003G005082E0LogP4 = N3.frac (91143978079001348205159386794313327153577096964069459044076551655134506522430232994900511361) (160377556327126309398759944131954820015399284138347678275440960816693662842264472169638500062890625) := rfl
  have hBridge2 : q11EdgeS003G005082E0LogP3 = N3.frac (932815996313503247170353388236057712532808652088556874365320251036129) (45066900875598301143194355541359163526753766453579810241389754132464390625) := rfl
  have hBridge3 : q11EdgeS003G005082E0LogY = N3.frac (-312583462447) (1886439793105) := rfl
  have hInt4 : (1886439793105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1886439793105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3558655093010035205541025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-312583462447 : Int) * (-312583462447 : Int) * (3558655093010035205541025 : Int) = (97708420995355059227809 : Int) * 1886439793105 * 1886439793105 := rfl
  have hBridge8 : (q11EdgeS003G005082E0LogY * q11EdgeS003G005082E0LogY) = N3.frac (97708420995355059227809) (3558655093010035205541025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082E0LogY ^ 2) = (q11EdgeS003G005082E0LogY * q11EdgeS003G005082E0LogY) := pow_two q11EdgeS003G005082E0LogY
  have hBridge10 : (q11EdgeS003G005082E0LogY ^ 2) = N3.frac (97708420995355059227809) (3558655093010035205541025) := hBridge9.trans hBridge8
  have hInt11 : (45066900875598301143194355541359163526753766453579810241389754132464390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3558655093010035205541025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (160377556327126309398759944131954820015399284138347678275440960816693662842264472169638500062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (932815996313503247170353388236057712532808652088556874365320251036129 : Int) * (97708420995355059227809 : Int) * (160377556327126309398759944131954820015399284138347678275440960816693662842264472169638500062890625 : Int) = (91143978079001348205159386794313327153577096964069459044076551655134506522430232994900511361 : Int) * 45066900875598301143194355541359163526753766453579810241389754132464390625 * 3558655093010035205541025 := rfl
  have hBridge15 : (q11EdgeS003G005082E0LogP3 * (q11EdgeS003G005082E0LogY ^ 2)) = N3.frac (91143978079001348205159386794313327153577096964069459044076551655134506522430232994900511361) (160377556327126309398759944131954820015399284138347678275440960816693662842264472169638500062890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (160377556327126309398759944131954820015399284138347678275440960816693662842264472169638500062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (160377556327126309398759944131954820015399284138347678275440960816693662842264472169638500062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (91143978079001348205159386794313327153577096964069459044076551655134506522430232994900511361 : Int) * 160377556327126309398759944131954820015399284138347678275440960816693662842264472169638500062890625 = (91143978079001348205159386794313327153577096964069459044076551655134506522430232994900511361 : Int) * 160377556327126309398759944131954820015399284138347678275440960816693662842264472169638500062890625 := rfl
  have hBridge19 : (q11EdgeS003G005082E0LogP3 * (q11EdgeS003G005082E0LogY ^ 2)) = q11EdgeS003G005082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082E0LogY ^ 2) 3 q11EdgeS003G005082E0LogP3 q11EdgeS003G005082E0LogP4 q11EdgeS003G005082E0LogP3_exact hBridge19
theorem q11EdgeS003G005082E0LogP5_exact : (q11EdgeS003G005082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G005082E0LogP5 := by
  have hBridge1 : q11EdgeS003G005082E0LogP5 = N3.frac (8905534181334476610078471637866403861445832852206781768700752390474176588371342174737563204666613753193615891638049) (570728407628031836738100870057169978621315813371068573371636397044857991840612253694115503799361796137805414810978525390625) := rfl
  have hBridge2 : q11EdgeS003G005082E0LogP4 = N3.frac (91143978079001348205159386794313327153577096964069459044076551655134506522430232994900511361) (160377556327126309398759944131954820015399284138347678275440960816693662842264472169638500062890625) := rfl
  have hBridge3 : q11EdgeS003G005082E0LogY = N3.frac (-312583462447) (1886439793105) := rfl
  have hInt4 : (1886439793105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1886439793105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3558655093010035205541025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-312583462447 : Int) * (-312583462447 : Int) * (3558655093010035205541025 : Int) = (97708420995355059227809 : Int) * 1886439793105 * 1886439793105 := rfl
  have hBridge8 : (q11EdgeS003G005082E0LogY * q11EdgeS003G005082E0LogY) = N3.frac (97708420995355059227809) (3558655093010035205541025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082E0LogY ^ 2) = (q11EdgeS003G005082E0LogY * q11EdgeS003G005082E0LogY) := pow_two q11EdgeS003G005082E0LogY
  have hBridge10 : (q11EdgeS003G005082E0LogY ^ 2) = N3.frac (97708420995355059227809) (3558655093010035205541025) := hBridge9.trans hBridge8
  have hInt11 : (160377556327126309398759944131954820015399284138347678275440960816693662842264472169638500062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3558655093010035205541025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (570728407628031836738100870057169978621315813371068573371636397044857991840612253694115503799361796137805414810978525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (91143978079001348205159386794313327153577096964069459044076551655134506522430232994900511361 : Int) * (97708420995355059227809 : Int) * (570728407628031836738100870057169978621315813371068573371636397044857991840612253694115503799361796137805414810978525390625 : Int) = (8905534181334476610078471637866403861445832852206781768700752390474176588371342174737563204666613753193615891638049 : Int) * 160377556327126309398759944131954820015399284138347678275440960816693662842264472169638500062890625 * 3558655093010035205541025 := rfl
  have hBridge15 : (q11EdgeS003G005082E0LogP4 * (q11EdgeS003G005082E0LogY ^ 2)) = N3.frac (8905534181334476610078471637866403861445832852206781768700752390474176588371342174737563204666613753193615891638049) (570728407628031836738100870057169978621315813371068573371636397044857991840612253694115503799361796137805414810978525390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (570728407628031836738100870057169978621315813371068573371636397044857991840612253694115503799361796137805414810978525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (570728407628031836738100870057169978621315813371068573371636397044857991840612253694115503799361796137805414810978525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8905534181334476610078471637866403861445832852206781768700752390474176588371342174737563204666613753193615891638049 : Int) * 570728407628031836738100870057169978621315813371068573371636397044857991840612253694115503799361796137805414810978525390625 = (8905534181334476610078471637866403861445832852206781768700752390474176588371342174737563204666613753193615891638049 : Int) * 570728407628031836738100870057169978621315813371068573371636397044857991840612253694115503799361796137805414810978525390625 := rfl
  have hBridge19 : (q11EdgeS003G005082E0LogP4 * (q11EdgeS003G005082E0LogY ^ 2)) = q11EdgeS003G005082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082E0LogY ^ 2) 4 q11EdgeS003G005082E0LogP4 q11EdgeS003G005082E0LogP5 q11EdgeS003G005082E0LogP4_exact hBridge19
theorem q11EdgeS003G005082E0LogP6_exact : (q11EdgeS003G005082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G005082E0LogP6 := by
  have hBridge1 : q11EdgeS003G005082E0LogP6 = N3.frac (870145682978353703615179041025141406187478838551170541089089252698091342161518994589278914043494079156774106590984576418592311698063304641) (2031025554531002922252836368341828443600379723292381586721735848219778329463543366701975368052759406904592684196527163038171851004127283652587890625) := rfl
  have hBridge2 : q11EdgeS003G005082E0LogP5 = N3.frac (8905534181334476610078471637866403861445832852206781768700752390474176588371342174737563204666613753193615891638049) (570728407628031836738100870057169978621315813371068573371636397044857991840612253694115503799361796137805414810978525390625) := rfl
  have hBridge3 : q11EdgeS003G005082E0LogY = N3.frac (-312583462447) (1886439793105) := rfl
  have hInt4 : (1886439793105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1886439793105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3558655093010035205541025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-312583462447 : Int) * (-312583462447 : Int) * (3558655093010035205541025 : Int) = (97708420995355059227809 : Int) * 1886439793105 * 1886439793105 := rfl
  have hBridge8 : (q11EdgeS003G005082E0LogY * q11EdgeS003G005082E0LogY) = N3.frac (97708420995355059227809) (3558655093010035205541025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082E0LogY ^ 2) = (q11EdgeS003G005082E0LogY * q11EdgeS003G005082E0LogY) := pow_two q11EdgeS003G005082E0LogY
  have hBridge10 : (q11EdgeS003G005082E0LogY ^ 2) = N3.frac (97708420995355059227809) (3558655093010035205541025) := hBridge9.trans hBridge8
  have hInt11 : (570728407628031836738100870057169978621315813371068573371636397044857991840612253694115503799361796137805414810978525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3558655093010035205541025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2031025554531002922252836368341828443600379723292381586721735848219778329463543366701975368052759406904592684196527163038171851004127283652587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8905534181334476610078471637866403861445832852206781768700752390474176588371342174737563204666613753193615891638049 : Int) * (97708420995355059227809 : Int) * (2031025554531002922252836368341828443600379723292381586721735848219778329463543366701975368052759406904592684196527163038171851004127283652587890625 : Int) = (870145682978353703615179041025141406187478838551170541089089252698091342161518994589278914043494079156774106590984576418592311698063304641 : Int) * 570728407628031836738100870057169978621315813371068573371636397044857991840612253694115503799361796137805414810978525390625 * 3558655093010035205541025 := rfl
  have hBridge15 : (q11EdgeS003G005082E0LogP5 * (q11EdgeS003G005082E0LogY ^ 2)) = N3.frac (870145682978353703615179041025141406187478838551170541089089252698091342161518994589278914043494079156774106590984576418592311698063304641) (2031025554531002922252836368341828443600379723292381586721735848219778329463543366701975368052759406904592684196527163038171851004127283652587890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2031025554531002922252836368341828443600379723292381586721735848219778329463543366701975368052759406904592684196527163038171851004127283652587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2031025554531002922252836368341828443600379723292381586721735848219778329463543366701975368052759406904592684196527163038171851004127283652587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (870145682978353703615179041025141406187478838551170541089089252698091342161518994589278914043494079156774106590984576418592311698063304641 : Int) * 2031025554531002922252836368341828443600379723292381586721735848219778329463543366701975368052759406904592684196527163038171851004127283652587890625 = (870145682978353703615179041025141406187478838551170541089089252698091342161518994589278914043494079156774106590984576418592311698063304641 : Int) * 2031025554531002922252836368341828443600379723292381586721735848219778329463543366701975368052759406904592684196527163038171851004127283652587890625 := rfl
  have hBridge19 : (q11EdgeS003G005082E0LogP5 * (q11EdgeS003G005082E0LogY ^ 2)) = q11EdgeS003G005082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082E0LogY ^ 2) 5 q11EdgeS003G005082E0LogP5 q11EdgeS003G005082E0LogP6 q11EdgeS003G005082E0LogP5_exact hBridge19
def q11EdgeS003G005082E0LogPositive : QI := ⟨((959300323773 : Rat) / 549755813888), ((959300323935 : Rat) / 549755813888)⟩
theorem q11EdgeS003G005082E0LogPositive_exact : logPos q11EdgeS003G005082E0LogArgument q11EdgeS003G005082E0LogK = q11EdgeS003G005082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G005082E0LogArgument q11EdgeS003G005082E0LogK q11EdgeS003G005082E0LogDown q11EdgeS003G005082E0LogUp q11EdgeS003G005082E0LogY q11EdgeS003G005082E0LogH0 q11EdgeS003G005082E0LogP6 q11EdgeS003G005082E0LogPositive
    q11EdgeS003G005082E0LogDown_exact q11EdgeS003G005082E0LogUp_exact q11EdgeS003G005082E0LogY_exact q11EdgeS003G005082E0LogH0_exact q11EdgeS003G005082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G005082E0LogDown = N3.frac (786928165329) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G005082E0LogUp = N3.frac (393464082665) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G005082E0LogY = N3.frac (-312583462447) (1886439793105) := rfl
  have hBridge7 : q11EdgeS003G005082E0LogH0 = N3.frac (57027919888578474365959300589047736848314436435048360844364906925827392255723751656919711911176264118001578506948383209607716) (56502112355175151837071986135659827883510265523735788763792003307440941192220613115717434876136817817642736066286874013671875) := rfl
  have hBridge8 : q11EdgeS003G005082E0LogP6 = N3.frac (870145682978353703615179041025141406187478838551170541089089252698091342161518994589278914043494079156774106590984576418592311698063304641) (2031025554531002922252836368341828443600379723292381586721735848219778329463543366701975368052759406904592684196527163038171851004127283652587890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (786928165329 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 786928165328 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G005082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1886439793105 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1886439793104 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-312583462447 : Int) * 1 < (0 : Int) * 1886439793105 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 312583462446 rfl
  have hBridge16 : q11EdgeS003G005082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G005082E0LogY) = N3.frac (312583462447) (1886439793105) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-312583462447) (1886439793105))
  have hInt18 : (1886439793105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (56502112355175151837071986135659827883510265523735788763792003307440941192220613115717434876136817817642736066286874013671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (106587833141292077707563038194745554175229015335739755822251770434542364809659125441530247271380849905587040643692332179928372816357421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-312583462447 : Int) * (57027919888578474365959300589047736848314436435048360844364906925827392255723751656919711911176264118001578506948383209607716 : Int) * (106587833141292077707563038194745554175229015335739755822251770434542364809659125441530247271380849905587040643692332179928372816357421875 : Int) = (-17825984654921993966184391170806988230615433776642907856623443095614016881570963946856716795881224354527099991913422271567778823887441052 : Int) * 1886439793105 * 56502112355175151837071986135659827883510265523735788763792003307440941192220613115717434876136817817642736066286874013671875 := rfl
  have hBridge22 : (q11EdgeS003G005082E0LogY * q11EdgeS003G005082E0LogH0) = N3.frac (-17825984654921993966184391170806988230615433776642907856623443095614016881570963946856716795881224354527099991913422271567778823887441052) (106587833141292077707563038194745554175229015335739755822251770434542364809659125441530247271380849905587040643692332179928372816357421875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (106587833141292077707563038194745554175229015335739755822251770434542364809659125441530247271380849905587040643692332179928372816357421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (106587833141292077707563038194745554175229015335739755822251770434542364809659125441530247271380849905587040643692332179928372816357421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-17825984654921993966184391170806988230615433776642907856623443095614016881570963946856716795881224354527099991913422271567778823887441052 : Int) * (106587833141292077707563038194745554175229015335739755822251770434542364809659125441530247271380849905587040643692332179928372816357421875 : Int) = (-35651969309843987932368782341613976461230867553285815713246886191228033763141927893713433591762448709054199983826844543135557647774882104 : Int) * 1 * 106587833141292077707563038194745554175229015335739755822251770434542364809659125441530247271380849905587040643692332179928372816357421875 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G005082E0LogY * q11EdgeS003G005082E0LogH0)) = N3.frac (-35651969309843987932368782341613976461230867553285815713246886191228033763141927893713433591762448709054199983826844543135557647774882104) (106587833141292077707563038194745554175229015335739755822251770434542364809659125441530247271380849905587040643692332179928372816357421875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1886439793105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2031025554531002922252836368341828443600379723292381586721735848219778329463543366701975368052759406904592684196527163038171851004127283652587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3831407426880433047962791039194178421062904486507117469878062988722180314402169274321469559504253682285442331649993304601241509825660759474673549088453369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (312583462447 : Int) * (870145682978353703615179041025141406187478838551170541089089252698091342161518994589278914043494079156774106590984576418592311698063304641 : Int) * (3831407426880433047962791039194178421062904486507117469878062988722180314402169274321469559504253682285442331649993304601241509825660759474673549088453369140625 : Int) = (271993150418683392027878685909463761123868564971866992718414000902185128481121000453675061616723472416768344373245002531697251616274489788878744316527 : Int) * 1886439793105 * 2031025554531002922252836368341828443600379723292381586721735848219778329463543366701975368052759406904592684196527163038171851004127283652587890625 := rfl
  have hBridge32 : ((-q11EdgeS003G005082E0LogY) * q11EdgeS003G005082E0LogP6) = N3.frac (271993150418683392027878685909463761123868564971866992718414000902185128481121000453675061616723472416768344373245002531697251616274489788878744316527) (3831407426880433047962791039194178421062904486507117469878062988722180314402169274321469559504253682285442331649993304601241509825660759474673549088453369140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1886439793105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1886439793105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3558655093010035205541025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-312583462447 : Int) * (-312583462447 : Int) * (3558655093010035205541025 : Int) = (97708420995355059227809 : Int) * 1886439793105 * 1886439793105 := rfl
  have hBridge37 : (q11EdgeS003G005082E0LogY * q11EdgeS003G005082E0LogY) = N3.frac (97708420995355059227809) (3558655093010035205541025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G005082E0LogY ^ 2) = (q11EdgeS003G005082E0LogY * q11EdgeS003G005082E0LogY) := pow_two q11EdgeS003G005082E0LogY
  have hBridge39 : (q11EdgeS003G005082E0LogY ^ 2) = N3.frac (97708420995355059227809) (3558655093010035205541025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3558655093010035205541025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3558655093010035205541025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3558655093010035205541025 - (97708420995355059227809 : Int) * 1) * (3558655093010035205541025 : Int) = (3460946672014680146313216 : Int) * 1 * 3558655093010035205541025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G005082E0LogY ^ 2)) = N3.frac (3460946672014680146313216) (3558655093010035205541025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3831407426880433047962791039194178421062904486507117469878062988722180314402169274321469559504253682285442331649993304601241509825660759474673549088453369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3558655093010035205541025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3726210165531422698057358660049361855815243143468829955517457760933449098276359995336477973627866711645730231815016597034619141766505764639760134963200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3460946672014680146313216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (271993150418683392027878685909463761123868564971866992718414000902185128481121000453675061616723472416768344373245002531697251616274489788878744316527 : Int) * 3558655093010035205541025 * (3726210165531422698057358660049361855815243143468829955517457760933449098276359995336477973627866711645730231815016597034619141766505764639760134963200000000000 : Int) = (271993150418683392027878685909463761123868564971866992718414000902185128481121000453675061616723472416768344373245002531697251616274489788878744316527 : Int) * 3831407426880433047962791039194178421062904486507117469878062988722180314402169274321469559504253682285442331649993304601241509825660759474673549088453369140625 * (3460946672014680146313216 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G005082E0LogY) * q11EdgeS003G005082E0LogP6) / ((1 : Rat) - (q11EdgeS003G005082E0LogY ^ 2))) = N3.frac (271993150418683392027878685909463761123868564971866992718414000902185128481121000453675061616723472416768344373245002531697251616274489788878744316527) (3726210165531422698057358660049361855815243143468829955517457760933449098276359995336477973627866711645730231815016597034619141766505764639760134963200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3726210165531422698057358660049361855815243143468829955517457760933449098276359995336477973627866711645730231815016597034619141766505764639760134963200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1863105082765711349028679330024680927907621571734414977758728880466724549138179997668238986813933355822865115907508298517309570883252882319880067481600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (271993150418683392027878685909463761123868564971866992718414000902185128481121000453675061616723472416768344373245002531697251616274489788878744316527 : Int) * (1863105082765711349028679330024680927907621571734414977758728880466724549138179997668238986813933355822865115907508298517309570883252882319880067481600000000000 : Int) = (271993150418683392027878685909463761123868564971866992718414000902185128481121000453675061616723472416768344373245002531697251616274489788878744316527 : Int) * 1 * 3726210165531422698057358660049361855815243143468829955517457760933449098276359995336477973627866711645730231815016597034619141766505764639760134963200000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G005082E0LogY) * q11EdgeS003G005082E0LogP6) / ((1 : Rat) - (q11EdgeS003G005082E0LogY ^ 2)))) = N3.frac (271993150418683392027878685909463761123868564971866992718414000902185128481121000453675061616723472416768344373245002531697251616274489788878744316527) (1863105082765711349028679330024680927907621571734414977758728880466724549138179997668238986813933355822865115907508298517309570883252882319880067481600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS003G005082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS003G005082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G005082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G005082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((393464082665 : Int) * 1099511627776 - (786928165329 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G005082E0LogUp - q11EdgeS003G005082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (786928165329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (786928165329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (786928165329 : Int) = (1 : Int) * 1099511627776 * (786928165329 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G005082E0LogUp - q11EdgeS003G005082E0LogDown) / q11EdgeS003G005082E0LogDown) = N3.frac (1) (786928165329) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (106587833141292077707563038194745554175229015335739755822251770434542364809659125441530247271380849905587040643692332179928372816357421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1863105082765711349028679330024680927907621571734414977758728880466724549138179997668238986813933355822865115907508298517309570883252882319880067481600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (12296493546253694903589283578162894124190302373447138853207610611080382024311987984610377312971960148430909764989554770214243167829469023311208445378560000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-35651969309843987932368782341613976461230867553285815713246886191228033763141927893713433591762448709054199983826844543135557647774882104 : Int) * 1863105082765711349028679330024680927907621571734414977758728880466724549138179997668238986813933355822865115907508298517309570883252882319880067481600000000000 - (271993150418683392027878685909463761123868564971866992718414000902185128481121000453675061616723472416768344373245002531697251616274489788878744316527 : Int) * 106587833141292077707563038194745554175229015335739755822251770434542364809659125441530247271380849905587040643692332179928372816357421875) * (12296493546253694903589283578162894124190302373447138853207610611080382024311987984610377312971960148430909764989554770214243167829469023311208445378560000000000 : Int) = (-4112985486250956892748733538094758170903302278824856604955552253403630656735176506896032284809612114957626706680399931475325840198450815584566851160765201058627 : Int) * 106587833141292077707563038194745554175229015335739755822251770434542364809659125441530247271380849905587040643692332179928372816357421875 * 1863105082765711349028679330024680927907621571734414977758728880466724549138179997668238986813933355822865115907508298517309570883252882319880067481600000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G005082E0LogY * q11EdgeS003G005082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G005082E0LogY) * q11EdgeS003G005082E0LogP6) / ((1 : Rat) - (q11EdgeS003G005082E0LogY ^ 2))))) = N3.frac (-4112985486250956892748733538094758170903302278824856604955552253403630656735176506896032284809612114957626706680399931475325840198450815584566851160765201058627) (12296493546253694903589283578162894124190302373447138853207610611080382024311987984610377312971960148430909764989554770214243167829469023311208445378560000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G005082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (12296493546253694903589283578162894124190302373447138853207610611080382024311987984610377312971960148430909764989554770214243167829469023311208445378560000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (600414723938168696464320487214985064657729608078473576816777861869159278530858788311053579734958991622603015868630604014367342179173292153867599872000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-4112985486250956892748733538094758170903302278824856604955552253403630656735176506896032284809612114957626706680399931475325840198450815584566851160765201058627 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 12296493546253694903589283578162894124190302373447138853207610611080382024311987984610377312971960148430909764989554770214243167829469023311208445378560000000000) * (600414723938168696464320487214985064657729608078473576816777861869159278530858788311053579734958991622603015868630604014367342179173292153867599872000000000000000000000 : Int) = (1047697949747411099549053916752268207457972036429471053800012619413075888836446880472143056670556374463758627837155027833250737372528656523644492939681039297793797299497 : Int) * 12296493546253694903589283578162894124190302373447138853207610611080382024311987984610377312971960148430909764989554770214243167829469023311208445378560000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G005082E0LogY * q11EdgeS003G005082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G005082E0LogY) * q11EdgeS003G005082E0LogP6) / ((1 : Rat) - (q11EdgeS003G005082E0LogY ^ 2))))) + ((q11EdgeS003G005082E0LogK : Rat) * L2.lo)) = N3.frac (1047697949747411099549053916752268207457972036429471053800012619413075888836446880472143056670556374463758627837155027833250737372528656523644492939681039297793797299497) (600414723938168696464320487214985064657729608078473576816777861869159278530858788311053579734958991622603015868630604014367342179173292153867599872000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (106587833141292077707563038194745554175229015335739755822251770434542364809659125441530247271380849905587040643692332179928372816357421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1863105082765711349028679330024680927907621571734414977758728880466724549138179997668238986813933355822865115907508298517309570883252882319880067481600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (61482467731268474517946417890814470620951511867235694266038053055401910121559939923051886564859800742154548824947773851071215839147345116556042226892800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-35651969309843987932368782341613976461230867553285815713246886191228033763141927893713433591762448709054199983826844543135557647774882104 : Int) * 1863105082765711349028679330024680927907621571734414977758728880466724549138179997668238986813933355822865115907508298517309570883252882319880067481600000000000 + (271993150418683392027878685909463761123868564971866992718414000902185128481121000453675061616723472416768344373245002531697251616274489788878744316527 : Int) * 106587833141292077707563038194745554175229015335739755822251770434542364809659125441530247271380849905587040643692332179928372816357421875) * (61482467731268474517946417890814470620951511867235694266038053055401910121559939923051886564859800742154548824947773851071215839147345116556042226892800000000000 : Int) = (-20564927413303236536110563816633797584491903159948957736634539747602829224131664054726175394105506508084384353895288928742459033900235471248717929737828880402353 : Int) * 106587833141292077707563038194745554175229015335739755822251770434542364809659125441530247271380849905587040643692332179928372816357421875 * 1863105082765711349028679330024680927907621571734414977758728880466724549138179997668238986813933355822865115907508298517309570883252882319880067481600000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G005082E0LogY * q11EdgeS003G005082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G005082E0LogY) * q11EdgeS003G005082E0LogP6) / ((1 : Rat) - (q11EdgeS003G005082E0LogY ^ 2))))) = N3.frac (-20564927413303236536110563816633797584491903159948957736634539747602829224131664054726175394105506508084384353895288928742459033900235471248717929737828880402353) (61482467731268474517946417890814470620951511867235694266038053055401910121559939923051886564859800742154548824947773851071215839147345116556042226892800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (61482467731268474517946417890814470620951511867235694266038053055401910121559939923051886564859800742154548824947773851071215839147345116556042226892800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (786928165329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (61482467731268474517946417890814470620951511867235694266038053055401910121559939923051886564859800742154548824947773851071215839147345116556042226892800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-20564927413303236536110563816633797584491903159948957736634539747602829224131664054726175394105506508084384353895288928742459033900235471248717929737828880402353 : Int) * 786928165329 + (1 : Int) * 61482467731268474517946417890814470620951511867235694266038053055401910121559939923051886564859800742154548824947773851071215839147345116556042226892800000000000) * (61482467731268474517946417890814470620951511867235694266038053055401910121559939923051886564859800742154548824947773851071215839147345116556042226892800000000000 : Int) = (-20564927413225106828165031328793733772070811996774727571441616490220668679176876357133174910490900176824587193429338033425794482578846970108451170774628880402353 : Int) * 61482467731268474517946417890814470620951511867235694266038053055401910121559939923051886564859800742154548824947773851071215839147345116556042226892800000000000 * 786928165329 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G005082E0LogY * q11EdgeS003G005082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G005082E0LogY) * q11EdgeS003G005082E0LogP6) / ((1 : Rat) - (q11EdgeS003G005082E0LogY ^ 2))))) + ((q11EdgeS003G005082E0LogUp - q11EdgeS003G005082E0LogDown) / q11EdgeS003G005082E0LogDown)) = N3.frac (-20564927413225106828165031328793733772070811996774727571441616490220668679176876357133174910490900176824587193429338033425794482578846970108451170774628880402353) (61482467731268474517946417890814470620951511867235694266038053055401910121559939923051886564859800742154548824947773851071215839147345116556042226892800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G005082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (61482467731268474517946417890814470620951511867235694266038053055401910121559939923051886564859800742154548824947773851071215839147345116556042226892800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (600414723938168696464320487214985064657729608078473576816777861869159278530858788311053579734958991622603015868630604014367342179173292153867599872000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-20564927413225106828165031328793733772070811996774727571441616490220668679176876357133174910490900176824587193429338033425794482578846970108451170774628880402353 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 61482467731268474517946417890814470620951511867235694266038053055401910121559939923051886564859800742154548824947773851071215839147345116556042226892800000000000) * (600414723938168696464320487214985064657729608078473576816777861869159278530858788311053579734958991622603015868630604014367342179173292153867599872000000000000000000000 : Int) = (1047697949923482170210802781643614520993123781068357761467971597073224245157707821258404699677605595340054545802655428479513416717140477122937429780956812347016943067863 : Int) * 61482467731268474517946417890814470620951511867235694266038053055401910121559939923051886564859800742154548824947773851071215839147345116556042226892800000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G005082E0LogY * q11EdgeS003G005082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G005082E0LogY) * q11EdgeS003G005082E0LogP6) / ((1 : Rat) - (q11EdgeS003G005082E0LogY ^ 2))))) + ((q11EdgeS003G005082E0LogUp - q11EdgeS003G005082E0LogDown) / q11EdgeS003G005082E0LogDown)) + ((q11EdgeS003G005082E0LogK : Rat) * L2.hi)) = N3.frac (1047697949923482170210802781643614520993123781068357761467971597073224245157707821258404699677605595340054545802655428479513416717140477122937429780956812347016943067863) (600414723938168696464320487214985064657729608078473576816777861869159278530858788311053579734958991622603015868630604014367342179173292153867599872000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (600414723938168696464320487214985064657729608078473576816777861869159278530858788311053579734958991622603015868630604014367342179173292153867599872000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1918600647546 : Int) * 600414723938168696464320487214985064657729608078473576816777861869159278530858788311053579734958991622603015868630604014367342179173292153867599872000000000000000000000 ≤ (1047697949747411099549053916752268207457972036429471053800012619413075888836446880472143056670556374463758627837155027833250737372528656523644492939681039297793797299497 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 430537805198244113530252955209791968921092118405166360806314557659889387010985913985989877338912516747320375561814753544423358159739681278812186448682074366139456028672 rfl
  have hInt115 : (1047697949747411099549053916752268207457972036429471053800012619413075888836446880472143056670556374463758627837155027833250737372528656523644492939681039297793797299497 : Int) * 1099511627776 < ((1918600647546 : Int)+1) * 600414723938168696464320487214985064657729608078473576816777861869159278530858788311053579734958991622603015868630604014367342179173292153867599872000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 169876918739924582934067532005193095736637489673307216010463304209269891519872874325063702396046474875282640306815850469943984019433610875055413423317925633860543971327 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G005082E0LogY * q11EdgeS003G005082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G005082E0LogY) * q11EdgeS003G005082E0LogP6) / ((1 : Rat) - (q11EdgeS003G005082E0LogY ^ 2))))) + ((q11EdgeS003G005082E0LogK : Rat) * L2.lo))) = N3.frac (1918600647546) 1099511627776 := root129_rdn_cert (1918600647546 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (600414723938168696464320487214985064657729608078473576816777861869159278530858788311053579734958991622603015868630604014367342179173292153867599872000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1918600647870 : Int)-1) * 600414723938168696464320487214985064657729608078473576816777861869159278530858788311053579734958991622603015868630604014367342179173292153867599872000000000000000000000 < (1047697949923482170210802781643614520993123781068357761467971597073224245157707821258404699677605595340054545802655428479513416717140477122937429780956812347016943067863 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 88771480732367091159218155941171827543033965505237495689604158361918622295285690028579911195844118358053974946570593977047556266231136590262397656774050397566363762687 rfl
  have hInt119 : (1047697949923482170210802781643614520993123781068357761467971597073224245157707821258404699677605595340054545802655428479513416717140477122937429780956812347016943067863 : Int) * 1099511627776 ≤ (1918600647870 : Int) * 600414723938168696464320487214985064657729608078473576816777861869159278530858788311053579734958991622603015868630604014367342179173292153867599872000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 511643243205801605305102331273813237114695642573236081127173703507240656235573098282473668539114873264549040922060010037319785912942155563605202215225949602433636237312 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G005082E0LogY * q11EdgeS003G005082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G005082E0LogY) * q11EdgeS003G005082E0LogP6) / ((1 : Rat) - (q11EdgeS003G005082E0LogY ^ 2))))) + ((q11EdgeS003G005082E0LogUp - q11EdgeS003G005082E0LogDown) / q11EdgeS003G005082E0LogDown)) + ((q11EdgeS003G005082E0LogK : Rat) * L2.hi))) = N3.frac (1918600647870) 1099511627776 := root129_rup_cert (1918600647870 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G005082E0LogPositive.lo = N3.frac (959300323773) (549755813888) := rfl
  have hBridge122 : q11EdgeS003G005082E0LogPositive.hi = N3.frac (959300323935) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1918600647546 : Int) * 549755813888 = (959300323773 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G005082E0LogY * q11EdgeS003G005082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G005082E0LogY) * q11EdgeS003G005082E0LogP6) / ((1 : Rat) - (q11EdgeS003G005082E0LogY ^ 2))))) + ((q11EdgeS003G005082E0LogK : Rat) * L2.lo))) = q11EdgeS003G005082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1918600647870 : Int) * 549755813888 = (959300323935 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G005082E0LogY * q11EdgeS003G005082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G005082E0LogY) * q11EdgeS003G005082E0LogP6) / ((1 : Rat) - (q11EdgeS003G005082E0LogY ^ 2))))) + ((q11EdgeS003G005082E0LogUp - q11EdgeS003G005082E0LogDown) / q11EdgeS003G005082E0LogDown)) + ((q11EdgeS003G005082E0LogK : Rat) * L2.hi))) = q11EdgeS003G005082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G005082E0LogValue : QI := ⟨((959300323773 : Rat) / 549755813888), ((959300323935 : Rat) / 549755813888)⟩
theorem q11EdgeS003G005082E0LogValue_exact : logI q11EdgeS003G005082E0LogArgument = q11EdgeS003G005082E0LogValue := by
  refine q11LogI082_exact q11EdgeS003G005082E0LogArgument q11EdgeS003G005082E0LogK q11EdgeS003G005082E0LogPositive q11EdgeS003G005082E0LogValue q11EdgeS003G005082E0LogK_exact q11EdgeS003G005082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G005082E0LogArgument = N3.frac (14582285592057003948501830679083247009121) (2546832302238645700942492969128025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2546832302238645700942492969128025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2546832302238645700942492969128024999999 rfl
  have hInt7 : (0 : Int) * 2546832302238645700942492969128025000000 < (14582285592057003948501830679083247009121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14582285592057003948501830679083247009120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G005082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G005082E0LogPositive.lo = N3.frac (959300323773) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G005082E0LogPositive.hi = N3.frac (959300323935) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G005082E0LogValue.lo = N3.frac (959300323773) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G005082E0LogValue.hi = N3.frac (959300323935) (549755813888) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (959300323773 : Int) * 549755813888 = (959300323773 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G005082E0LogPositive.lo = q11EdgeS003G005082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (959300323935 : Int) * 549755813888 = (959300323935 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G005082E0LogPositive.hi = q11EdgeS003G005082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G005082E0AtanMagnitude : Rat := ((120249984260451965489 : Rat) / 11055626505000000000)
def q11EdgeS003G005082E0AtanReduced : Rat := ((11055626505000000000 : Rat) / 120249984260451965489)
def q11EdgeS003G005082E0AtanRatio : Rat := ((11055626505000000000 : Rat) / 120249984260451965489)
def q11EdgeS003G005082E0AtanDown : Rat := ((50543831541 : Rat) / 549755813888)
def q11EdgeS003G005082E0AtanUp : Rat := ((101087663083 : Rat) / 1099511627776)
def q11EdgeS003G005082E0AtanIndex : Nat := 0
theorem q11EdgeS003G005082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G005082E0AtanArgument = q11EdgeS003G005082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS003G005082E0AtanArgument = N3.frac (120249984260451965489) (11055626505000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (11055626505000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11055626504999999999 rfl
  have hInt5 : (0 : Int) * 11055626505000000000 ≤ (120249984260451965489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 120249984260451965489 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G005082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G005082E0AtanMagnitude = N3.frac (120249984260451965489) (11055626505000000000) := rfl
  have hInt8 : (11055626505000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11055626505000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (120249984260451965489 : Int) * 11055626505000000000 = (120249984260451965489 : Int) * 11055626505000000000 := rfl
  have hBridge11 : q11EdgeS003G005082E0AtanArgument = q11EdgeS003G005082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G005082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS003G005082E0AtanMagnitude = q11EdgeS003G005082E0AtanReduced := by
  have hBridge1 : q11EdgeS003G005082E0AtanMagnitude = N3.frac (120249984260451965489) (11055626505000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (11055626505000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11055626504999999999 rfl
  have hInt5 : (1 : Int) * 11055626505000000000 < (120249984260451965489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 109194357755451965488 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G005082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (11055626505000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (120249984260451965489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (120249984260451965489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 11055626505000000000 * (120249984260451965489 : Int) = (11055626505000000000 : Int) * 1 * (120249984260451965489 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G005082E0AtanMagnitude) = N3.frac (11055626505000000000) (120249984260451965489) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G005082E0AtanReduced = N3.frac (11055626505000000000) (120249984260451965489) := rfl
  have hInt14 : (120249984260451965489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (120249984260451965489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11055626505000000000 : Int) * 120249984260451965489 = (11055626505000000000 : Int) * 120249984260451965489 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G005082E0AtanMagnitude) = q11EdgeS003G005082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G005082E0AtanIndex_exact : atIdx q11EdgeS003G005082E0AtanReduced = q11EdgeS003G005082E0AtanIndex := by
  have hBridge1 : q11EdgeS003G005082E0AtanReduced = N3.frac (11055626505000000000) (120249984260451965489) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (120249984260451965489 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 120249984260451965488 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (11055626505000000000 : Int) * 8 < (1 : Int) * 120249984260451965489 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31804972220451965488 rfl
  have hBridge13 : q11EdgeS003G005082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G005082E0AtanIndex]
theorem q11EdgeS003G005082E0AtanRatio_exact : (q11EdgeS003G005082E0AtanReduced - (q11EdgeS003G005082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS003G005082E0AtanReduced * ((q11EdgeS003G005082E0AtanIndex : Rat) / 4)) = q11EdgeS003G005082E0AtanRatio := by
  have hBridge1 : q11EdgeS003G005082E0AtanReduced = N3.frac (11055626505000000000) (120249984260451965489) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G005082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G005082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G005082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G005082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (120249984260451965489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (120249984260451965489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((11055626505000000000 : Int) * 1 - (0 : Int) * 120249984260451965489) * (120249984260451965489 : Int) = (11055626505000000000 : Int) * 120249984260451965489 * 1 := rfl
  have hBridge16 : (q11EdgeS003G005082E0AtanReduced - ((q11EdgeS003G005082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (11055626505000000000) (120249984260451965489) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (120249984260451965489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11055626505000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 120249984260451965489 * 1 := rfl
  have hBridge22 : (q11EdgeS003G005082E0AtanReduced * ((q11EdgeS003G005082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G005082E0AtanReduced * ((q11EdgeS003G005082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (120249984260451965489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (120249984260451965489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (11055626505000000000 : Int) * 1 * (120249984260451965489 : Int) = (11055626505000000000 : Int) * 120249984260451965489 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G005082E0AtanReduced - ((q11EdgeS003G005082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G005082E0AtanReduced * ((q11EdgeS003G005082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (11055626505000000000) (120249984260451965489) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G005082E0AtanRatio = N3.frac (11055626505000000000) (120249984260451965489) := rfl
  have hInt35 : (120249984260451965489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (120249984260451965489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (11055626505000000000 : Int) * 120249984260451965489 = (11055626505000000000 : Int) * 120249984260451965489 := rfl
  have hBridge38 : ((q11EdgeS003G005082E0AtanReduced - ((q11EdgeS003G005082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G005082E0AtanReduced * ((q11EdgeS003G005082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G005082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G005082E0AtanDown_exact : rdn q11EdgeS003G005082E0AtanRatio = q11EdgeS003G005082E0AtanDown := by
  have hBridge1 : q11EdgeS003G005082E0AtanRatio = N3.frac (11055626505000000000) (120249984260451965489) := rfl
  have hInt2 : 0 < (120249984260451965489 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (101087663082 : Int) * 120249984260451965489 ≤ (11055626505000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59668578483276622902 rfl
  have hInt4 : (11055626505000000000 : Int) * 1099511627776 < ((101087663082 : Int)+1) * 120249984260451965489 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60581405777175342586 rfl
  have hBridge5 : (rdn q11EdgeS003G005082E0AtanRatio) = N3.frac (101087663082) 1099511627776 := root129_rdn_cert (101087663082 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G005082E0AtanDown = N3.frac (50543831541) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (101087663082 : Int) * 549755813888 = (50543831541 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G005082E0AtanRatio) = q11EdgeS003G005082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G005082E0AtanUp_exact : rup q11EdgeS003G005082E0AtanRatio = q11EdgeS003G005082E0AtanUp := by
  have hBridge1 : q11EdgeS003G005082E0AtanRatio = N3.frac (11055626505000000000) (120249984260451965489) := rfl
  have hInt2 : 0 < (120249984260451965489 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((101087663083 : Int)-1) * 120249984260451965489 < (11055626505000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 59668578483276622901 rfl
  have hInt4 : (11055626505000000000 : Int) * 1099511627776 ≤ (101087663083 : Int) * 120249984260451965489 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 60581405777175342587 rfl
  have hBridge5 : (rup q11EdgeS003G005082E0AtanRatio) = N3.frac (101087663083) 1099511627776 := root129_rup_cert (101087663083 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G005082E0AtanUp = N3.frac (101087663083) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (101087663083 : Int) * 1099511627776 = (101087663083 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G005082E0AtanRatio) = q11EdgeS003G005082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G005082E0AtanH0 : Rat := ((138306248167862577796931961509627433806689313974486398373538427443837306109161307636834633610125308281975300951686072259 : Rat) / (55 * 2 ^ 390))
def q11EdgeS003G005082E0AtanH1 : Rat := ((456590034549005159972280464249392850820768794034090546916038074850724589182661206084204270176943 : Rat) / (165 * 2 ^ 312))
def q11EdgeS003G005082E0AtanH2 : Rat := ((301855312544273043925944796395478739850693597578332313963692101800868659 : Rat) / (55 * 2 ^ 234))
def q11EdgeS003G005082E0AtanH3 : Rat := ((998222278926580499650836427437754966853407033431 : Rat) / (77 * 2 ^ 156))
def q11EdgeS003G005082E0AtanH4 : Rat := ((3301553893778625352529855 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G005082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G005082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G005082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G005082E0AtanP1 : Rat := ((2554678906844986434681 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G005082E0AtanP2 : Rat := ((6526384317078694877785397152766907879571761 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G005082E0AtanP3 : Rat := ((16672816352804863561734921503090618863949284323373574040478643241 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G005082E0AtanP4 : Rat := ((42593692254210742521419888222658460077924864071025300722648981833798598672936748641121 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G005082E0AtanP5 : Rat := ((108813207166478865755853902844087674826547480555973125872835134346959493867707320021354784131711105377117401 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G005082E0AtanP6 : Rat := ((277982805134357272611093726805340001262912667555649327653769659421591300581417192996344827987915954419701960664747226632154984081 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G005082E0AtanH6_exact : hsum (-q11EdgeS003G005082E0AtanDown ^ 2) 6 0 = q11EdgeS003G005082E0AtanH6 := by
  have hBridge1 : q11EdgeS003G005082E0AtanDown = N3.frac (50543831541) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (50543831541 : Int) * (50543831541 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2554678906844986434681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G005082E0AtanDown * q11EdgeS003G005082E0AtanDown) = N3.frac (2554678906844986434681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082E0AtanDown ^ 2) = (q11EdgeS003G005082E0AtanDown * q11EdgeS003G005082E0AtanDown) := pow_two q11EdgeS003G005082E0AtanDown
  have hBridge8 : (q11EdgeS003G005082E0AtanDown ^ 2) = N3.frac (2554678906844986434681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G005082E0AtanDown ^ 2)) = N3.frac (-2554678906844986434681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2554678906844986434681) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G005082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G005082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G005082E0AtanH5_exact : hsum (-q11EdgeS003G005082E0AtanDown ^ 2) 5 1 = q11EdgeS003G005082E0AtanH5 := by
  have hBridge1 : q11EdgeS003G005082E0AtanDown = N3.frac (50543831541) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (50543831541 : Int) * (50543831541 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2554678906844986434681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G005082E0AtanDown * q11EdgeS003G005082E0AtanDown) = N3.frac (2554678906844986434681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082E0AtanDown ^ 2) = (q11EdgeS003G005082E0AtanDown * q11EdgeS003G005082E0AtanDown) := pow_two q11EdgeS003G005082E0AtanDown
  have hBridge8 : (q11EdgeS003G005082E0AtanDown ^ 2) = N3.frac (2554678906844986434681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G005082E0AtanDown ^ 2)) = N3.frac (-2554678906844986434681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2554678906844986434681) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G005082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G005082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2554678906844986434681 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G005082E0AtanDown ^ 2)) * q11EdgeS003G005082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G005082E0AtanDown ^ 2)) * q11EdgeS003G005082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G005082E0AtanDown ^ 2)) * q11EdgeS003G005082E0AtanH6)) = q11EdgeS003G005082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G005082E0AtanDown ^ 2) 5 0 q11EdgeS003G005082E0AtanH6 q11EdgeS003G005082E0AtanH5 q11EdgeS003G005082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_4d7830f4e12e1367 : q11EdgeS003G005082E0AtanH4 = N3.frac (3301553893778625352529855) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G005082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082E0AtanH4_exact : hsum (-q11EdgeS003G005082E0AtanDown ^ 2) 4 2 = q11EdgeS003G005082E0AtanH4 := by
  have hBridge1 : q11EdgeS003G005082E0AtanDown = N3.frac (50543831541) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (50543831541 : Int) * (50543831541 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2554678906844986434681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G005082E0AtanDown * q11EdgeS003G005082E0AtanDown) = N3.frac (2554678906844986434681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082E0AtanDown ^ 2) = (q11EdgeS003G005082E0AtanDown * q11EdgeS003G005082E0AtanDown) := pow_two q11EdgeS003G005082E0AtanDown
  have hBridge8 : (q11EdgeS003G005082E0AtanDown ^ 2) = N3.frac (2554678906844986434681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G005082E0AtanDown ^ 2)) = N3.frac (-2554678906844986434681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2554678906844986434681) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G005082E0AtanH4 = N3.frac (3301553893778625352529855) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4d7830f4e12e1367
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G005082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2554678906844986434681 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-2554678906844986434681 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G005082E0AtanDown ^ 2)) * q11EdgeS003G005082E0AtanH5) = N3.frac (-2554678906844986434681) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-2554678906844986434681 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3301553893778625352529855 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G005082E0AtanDown ^ 2)) * q11EdgeS003G005082E0AtanH5)) = N3.frac (3301553893778625352529855) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3301553893778625352529855 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3301553893778625352529855 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G005082E0AtanDown ^ 2)) * q11EdgeS003G005082E0AtanH5)) = q11EdgeS003G005082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G005082E0AtanDown ^ 2) 4 1 q11EdgeS003G005082E0AtanH5 q11EdgeS003G005082E0AtanH4 q11EdgeS003G005082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f6bf842722f0dbe6 : q11EdgeS003G005082E0AtanH3 = N3.frac (998222278926580499650836427437754966853407033431) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G005082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082E0AtanH3_exact : hsum (-q11EdgeS003G005082E0AtanDown ^ 2) 3 3 = q11EdgeS003G005082E0AtanH3 := by
  have hBridge1 : q11EdgeS003G005082E0AtanDown = N3.frac (50543831541) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (50543831541 : Int) * (50543831541 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2554678906844986434681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G005082E0AtanDown * q11EdgeS003G005082E0AtanDown) = N3.frac (2554678906844986434681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082E0AtanDown ^ 2) = (q11EdgeS003G005082E0AtanDown * q11EdgeS003G005082E0AtanDown) := pow_two q11EdgeS003G005082E0AtanDown
  have hBridge8 : (q11EdgeS003G005082E0AtanDown ^ 2) = N3.frac (2554678906844986434681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G005082E0AtanDown ^ 2)) = N3.frac (-2554678906844986434681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2554678906844986434681) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G005082E0AtanH3 = N3.frac (998222278926580499650836427437754966853407033431) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f6bf842722f0dbe6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G005082E0AtanH4 = N3.frac (3301553893778625352529855) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4d7830f4e12e1367
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2554678906844986434681 : Int) * (3301553893778625352529855 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-937156676916465230599556436384229880006655695 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G005082E0AtanDown ^ 2)) * q11EdgeS003G005082E0AtanH4) = N3.frac (-937156676916465230599556436384229880006655695) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-937156676916465230599556436384229880006655695 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (998222278926580499650836427437754966853407033431 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G005082E0AtanDown ^ 2)) * q11EdgeS003G005082E0AtanH4)) = N3.frac (998222278926580499650836427437754966853407033431) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (998222278926580499650836427437754966853407033431 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (998222278926580499650836427437754966853407033431 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G005082E0AtanDown ^ 2)) * q11EdgeS003G005082E0AtanH4)) = q11EdgeS003G005082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G005082E0AtanDown ^ 2) 3 2 q11EdgeS003G005082E0AtanH4 q11EdgeS003G005082E0AtanH3 q11EdgeS003G005082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ac6e9e103ff22323 : q11EdgeS003G005082E0AtanH2 = N3.frac (301855312544273043925944796395478739850693597578332313963692101800868659) (((55 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G005082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082E0AtanH2_exact : hsum (-q11EdgeS003G005082E0AtanDown ^ 2) 2 4 = q11EdgeS003G005082E0AtanH2 := by
  have hBridge1 : q11EdgeS003G005082E0AtanDown = N3.frac (50543831541) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (50543831541 : Int) * (50543831541 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2554678906844986434681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G005082E0AtanDown * q11EdgeS003G005082E0AtanDown) = N3.frac (2554678906844986434681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082E0AtanDown ^ 2) = (q11EdgeS003G005082E0AtanDown * q11EdgeS003G005082E0AtanDown) := pow_two q11EdgeS003G005082E0AtanDown
  have hBridge8 : (q11EdgeS003G005082E0AtanDown ^ 2) = N3.frac (2554678906844986434681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G005082E0AtanDown ^ 2)) = N3.frac (-2554678906844986434681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2554678906844986434681) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G005082E0AtanH2 = N3.frac (301855312544273043925944796395478739850693597578332313963692101800868659) (((55 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ac6e9e103ff22323
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G005082E0AtanH3 = N3.frac (998222278926580499650836427437754966853407033431) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f6bf842722f0dbe6
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2554678906844986434681 : Int) * (998222278926580499650836427437754966853407033431 : Int) * (((11 * 2 ^ 234 : Nat) : Int) : Int) = (-364305342902352544236892308942076011431039439432938892691792809260073 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G005082E0AtanDown ^ 2)) * q11EdgeS003G005082E0AtanH3) = N3.frac (-364305342902352544236892308942076011431039439432938892691792809260073) (((11 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 234 : Nat) : Int) + (-364305342902352544236892308942076011431039439432938892691792809260073 : Int) * 5) * (((55 * 2 ^ 234 : Nat) : Int) : Int) = (301855312544273043925944796395478739850693597578332313963692101800868659 : Int) * 5 * ((11 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G005082E0AtanDown ^ 2)) * q11EdgeS003G005082E0AtanH3)) = N3.frac (301855312544273043925944796395478739850693597578332313963692101800868659) (((55 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (301855312544273043925944796395478739850693597578332313963692101800868659 : Int) * ((55 * 2 ^ 234 : Nat) : Int) = (301855312544273043925944796395478739850693597578332313963692101800868659 : Int) * ((55 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G005082E0AtanDown ^ 2)) * q11EdgeS003G005082E0AtanH3)) = q11EdgeS003G005082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G005082E0AtanDown ^ 2) 2 3 q11EdgeS003G005082E0AtanH3 q11EdgeS003G005082E0AtanH2 q11EdgeS003G005082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_3937a6e4649b6705 : q11EdgeS003G005082E0AtanH1 = N3.frac (456590034549005159972280464249392850820768794034090546916038074850724589182661206084204270176943) (((165 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G005082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082E0AtanH1_exact : hsum (-q11EdgeS003G005082E0AtanDown ^ 2) 1 5 = q11EdgeS003G005082E0AtanH1 := by
  have hBridge1 : q11EdgeS003G005082E0AtanDown = N3.frac (50543831541) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (50543831541 : Int) * (50543831541 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2554678906844986434681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G005082E0AtanDown * q11EdgeS003G005082E0AtanDown) = N3.frac (2554678906844986434681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082E0AtanDown ^ 2) = (q11EdgeS003G005082E0AtanDown * q11EdgeS003G005082E0AtanDown) := pow_two q11EdgeS003G005082E0AtanDown
  have hBridge8 : (q11EdgeS003G005082E0AtanDown ^ 2) = N3.frac (2554678906844986434681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G005082E0AtanDown ^ 2)) = N3.frac (-2554678906844986434681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2554678906844986434681) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G005082E0AtanH1 = N3.frac (456590034549005159972280464249392850820768794034090546916038074850724589182661206084204270176943) (((165 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_3937a6e4649b6705
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G005082E0AtanH2 = N3.frac (301855312544273043925944796395478739850693597578332313963692101800868659) (((55 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ac6e9e103ff22323
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-2554678906844986434681 : Int) * (301855312544273043925944796395478739850693597578332313963692101800868659 : Int) * (((55 * 2 ^ 312 : Nat) : Int) : Int) = (-771143399875955180758326811823953766968668563657190542423881859943476676007762361597163562779 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((55 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G005082E0AtanDown ^ 2)) * q11EdgeS003G005082E0AtanH2) = N3.frac (-771143399875955180758326811823953766968668563657190542423881859943476676007762361597163562779) (((55 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 312 : Nat) : Int) + (-771143399875955180758326811823953766968668563657190542423881859943476676007762361597163562779 : Int) * 3) * (((165 * 2 ^ 312 : Nat) : Int) : Int) = (456590034549005159972280464249392850820768794034090546916038074850724589182661206084204270176943 : Int) * 3 * ((55 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G005082E0AtanDown ^ 2)) * q11EdgeS003G005082E0AtanH2)) = N3.frac (456590034549005159972280464249392850820768794034090546916038074850724589182661206084204270176943) (((165 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (456590034549005159972280464249392850820768794034090546916038074850724589182661206084204270176943 : Int) * ((165 * 2 ^ 312 : Nat) : Int) = (456590034549005159972280464249392850820768794034090546916038074850724589182661206084204270176943 : Int) * ((165 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G005082E0AtanDown ^ 2)) * q11EdgeS003G005082E0AtanH2)) = q11EdgeS003G005082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G005082E0AtanDown ^ 2) 1 4 q11EdgeS003G005082E0AtanH2 q11EdgeS003G005082E0AtanH1 q11EdgeS003G005082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_bc7e6b5fd1189f08 : q11EdgeS003G005082E0AtanH0 = N3.frac (138306248167862577796931961509627433806689313974486398373538427443837306109161307636834633610125308281975300951686072259) (((55 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G005082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082E0AtanH0_exact : hsum (-q11EdgeS003G005082E0AtanDown ^ 2) 0 6 = q11EdgeS003G005082E0AtanH0 := by
  have hBridge1 : q11EdgeS003G005082E0AtanDown = N3.frac (50543831541) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (50543831541 : Int) * (50543831541 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2554678906844986434681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G005082E0AtanDown * q11EdgeS003G005082E0AtanDown) = N3.frac (2554678906844986434681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082E0AtanDown ^ 2) = (q11EdgeS003G005082E0AtanDown * q11EdgeS003G005082E0AtanDown) := pow_two q11EdgeS003G005082E0AtanDown
  have hBridge8 : (q11EdgeS003G005082E0AtanDown ^ 2) = N3.frac (2554678906844986434681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G005082E0AtanDown ^ 2)) = N3.frac (-2554678906844986434681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2554678906844986434681) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G005082E0AtanH0 = N3.frac (138306248167862577796931961509627433806689313974486398373538427443837306109161307636834633610125308281975300951686072259) (((55 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_bc7e6b5fd1189f08
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G005082E0AtanH1 = N3.frac (456590034549005159972280464249392850820768794034090546916038074850724589182661206084204270176943) (((165 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_3937a6e4649b6705
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-2554678906844986434681 : Int) * (456590034549005159972280464249392850820768794034090546916038074850724589182661206084204270176943 : Int) * (((55 * 2 ^ 390 : Nat) : Int) : Int) = (-388813643445989030290259642878086787191368257551973897639565339107634526508873715343583607069594773664029574193920061 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((165 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G005082E0AtanDown ^ 2)) * q11EdgeS003G005082E0AtanH1) = N3.frac (-388813643445989030290259642878086787191368257551973897639565339107634526508873715343583607069594773664029574193920061) (((55 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 390 : Nat) : Int) + (-388813643445989030290259642878086787191368257551973897639565339107634526508873715343583607069594773664029574193920061 : Int) * 1) * (((55 * 2 ^ 390 : Nat) : Int) : Int) = (138306248167862577796931961509627433806689313974486398373538427443837306109161307636834633610125308281975300951686072259 : Int) * 1 * ((55 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G005082E0AtanDown ^ 2)) * q11EdgeS003G005082E0AtanH1)) = N3.frac (138306248167862577796931961509627433806689313974486398373538427443837306109161307636834633610125308281975300951686072259) (((55 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (138306248167862577796931961509627433806689313974486398373538427443837306109161307636834633610125308281975300951686072259 : Int) * ((55 * 2 ^ 390 : Nat) : Int) = (138306248167862577796931961509627433806689313974486398373538427443837306109161307636834633610125308281975300951686072259 : Int) * ((55 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G005082E0AtanDown ^ 2)) * q11EdgeS003G005082E0AtanH1)) = q11EdgeS003G005082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G005082E0AtanDown ^ 2) 0 5 q11EdgeS003G005082E0AtanH1 q11EdgeS003G005082E0AtanH0 q11EdgeS003G005082E0AtanH1_exact hBridge33
theorem q11EdgeS003G005082E0AtanP0_exact : (q11EdgeS003G005082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G005082E0AtanP0 := by
  have hBridge1 : q11EdgeS003G005082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G005082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_991d46042b8c2153 : q11EdgeS003G005082E0AtanP1 = N3.frac (2554678906844986434681) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G005082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082E0AtanP1_exact : (q11EdgeS003G005082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G005082E0AtanP1 := by
  have hBridge1 : q11EdgeS003G005082E0AtanP1 = N3.frac (2554678906844986434681) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_991d46042b8c2153
  have hBridge2 : q11EdgeS003G005082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G005082E0AtanDown = N3.frac (50543831541) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (50543831541 : Int) * (50543831541 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2554678906844986434681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G005082E0AtanDown * q11EdgeS003G005082E0AtanDown) = N3.frac (2554678906844986434681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082E0AtanDown ^ 2) = (q11EdgeS003G005082E0AtanDown * q11EdgeS003G005082E0AtanDown) := pow_two q11EdgeS003G005082E0AtanDown
  have hBridge10 : (q11EdgeS003G005082E0AtanDown ^ 2) = N3.frac (2554678906844986434681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2554678906844986434681 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2554678906844986434681 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G005082E0AtanP0 * (q11EdgeS003G005082E0AtanDown ^ 2)) = N3.frac (2554678906844986434681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2554678906844986434681 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (2554678906844986434681 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G005082E0AtanP0 * (q11EdgeS003G005082E0AtanDown ^ 2)) = q11EdgeS003G005082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082E0AtanDown ^ 2) 0 q11EdgeS003G005082E0AtanP0 q11EdgeS003G005082E0AtanP1 q11EdgeS003G005082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_770c8a6895ee7280 : q11EdgeS003G005082E0AtanP2 = N3.frac (6526384317078694877785397152766907879571761) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G005082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082E0AtanP2_exact : (q11EdgeS003G005082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G005082E0AtanP2 := by
  have hBridge1 : q11EdgeS003G005082E0AtanP2 = N3.frac (6526384317078694877785397152766907879571761) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_770c8a6895ee7280
  have hBridge2 : q11EdgeS003G005082E0AtanP1 = N3.frac (2554678906844986434681) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_991d46042b8c2153
  have hBridge3 : q11EdgeS003G005082E0AtanDown = N3.frac (50543831541) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (50543831541 : Int) * (50543831541 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2554678906844986434681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G005082E0AtanDown * q11EdgeS003G005082E0AtanDown) = N3.frac (2554678906844986434681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082E0AtanDown ^ 2) = (q11EdgeS003G005082E0AtanDown * q11EdgeS003G005082E0AtanDown) := pow_two q11EdgeS003G005082E0AtanDown
  have hBridge10 : (q11EdgeS003G005082E0AtanDown ^ 2) = N3.frac (2554678906844986434681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2554678906844986434681 : Int) * (2554678906844986434681 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (6526384317078694877785397152766907879571761 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G005082E0AtanP1 * (q11EdgeS003G005082E0AtanDown ^ 2)) = N3.frac (6526384317078694877785397152766907879571761) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6526384317078694877785397152766907879571761 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (6526384317078694877785397152766907879571761 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G005082E0AtanP1 * (q11EdgeS003G005082E0AtanDown ^ 2)) = q11EdgeS003G005082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082E0AtanDown ^ 2) 1 q11EdgeS003G005082E0AtanP1 q11EdgeS003G005082E0AtanP2 q11EdgeS003G005082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e6aa67b2e7896950 : q11EdgeS003G005082E0AtanP3 = N3.frac (16672816352804863561734921503090618863949284323373574040478643241) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G005082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082E0AtanP3_exact : (q11EdgeS003G005082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G005082E0AtanP3 := by
  have hBridge1 : q11EdgeS003G005082E0AtanP3 = N3.frac (16672816352804863561734921503090618863949284323373574040478643241) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e6aa67b2e7896950
  have hBridge2 : q11EdgeS003G005082E0AtanP2 = N3.frac (6526384317078694877785397152766907879571761) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_770c8a6895ee7280
  have hBridge3 : q11EdgeS003G005082E0AtanDown = N3.frac (50543831541) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (50543831541 : Int) * (50543831541 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2554678906844986434681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G005082E0AtanDown * q11EdgeS003G005082E0AtanDown) = N3.frac (2554678906844986434681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082E0AtanDown ^ 2) = (q11EdgeS003G005082E0AtanDown * q11EdgeS003G005082E0AtanDown) := pow_two q11EdgeS003G005082E0AtanDown
  have hBridge10 : (q11EdgeS003G005082E0AtanDown ^ 2) = N3.frac (2554678906844986434681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6526384317078694877785397152766907879571761 : Int) * (2554678906844986434681 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (16672816352804863561734921503090618863949284323373574040478643241 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G005082E0AtanP2 * (q11EdgeS003G005082E0AtanDown ^ 2)) = N3.frac (16672816352804863561734921503090618863949284323373574040478643241) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16672816352804863561734921503090618863949284323373574040478643241 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (16672816352804863561734921503090618863949284323373574040478643241 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G005082E0AtanP2 * (q11EdgeS003G005082E0AtanDown ^ 2)) = q11EdgeS003G005082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082E0AtanDown ^ 2) 2 q11EdgeS003G005082E0AtanP2 q11EdgeS003G005082E0AtanP3 q11EdgeS003G005082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_3e540c1a206c82a7 : q11EdgeS003G005082E0AtanP4 = N3.frac (42593692254210742521419888222658460077924864071025300722648981833798598672936748641121) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G005082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082E0AtanP4_exact : (q11EdgeS003G005082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G005082E0AtanP4 := by
  have hBridge1 : q11EdgeS003G005082E0AtanP4 = N3.frac (42593692254210742521419888222658460077924864071025300722648981833798598672936748641121) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_3e540c1a206c82a7
  have hBridge2 : q11EdgeS003G005082E0AtanP3 = N3.frac (16672816352804863561734921503090618863949284323373574040478643241) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e6aa67b2e7896950
  have hBridge3 : q11EdgeS003G005082E0AtanDown = N3.frac (50543831541) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (50543831541 : Int) * (50543831541 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2554678906844986434681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G005082E0AtanDown * q11EdgeS003G005082E0AtanDown) = N3.frac (2554678906844986434681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082E0AtanDown ^ 2) = (q11EdgeS003G005082E0AtanDown * q11EdgeS003G005082E0AtanDown) := pow_two q11EdgeS003G005082E0AtanDown
  have hBridge10 : (q11EdgeS003G005082E0AtanDown ^ 2) = N3.frac (2554678906844986434681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16672816352804863561734921503090618863949284323373574040478643241 : Int) * (2554678906844986434681 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (42593692254210742521419888222658460077924864071025300722648981833798598672936748641121 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G005082E0AtanP3 * (q11EdgeS003G005082E0AtanDown ^ 2)) = N3.frac (42593692254210742521419888222658460077924864071025300722648981833798598672936748641121) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (42593692254210742521419888222658460077924864071025300722648981833798598672936748641121 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (42593692254210742521419888222658460077924864071025300722648981833798598672936748641121 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G005082E0AtanP3 * (q11EdgeS003G005082E0AtanDown ^ 2)) = q11EdgeS003G005082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082E0AtanDown ^ 2) 3 q11EdgeS003G005082E0AtanP3 q11EdgeS003G005082E0AtanP4 q11EdgeS003G005082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_68ff5424b4804852 : q11EdgeS003G005082E0AtanP5 = N3.frac (108813207166478865755853902844087674826547480555973125872835134346959493867707320021354784131711105377117401) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G005082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082E0AtanP5_exact : (q11EdgeS003G005082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G005082E0AtanP5 := by
  have hBridge1 : q11EdgeS003G005082E0AtanP5 = N3.frac (108813207166478865755853902844087674826547480555973125872835134346959493867707320021354784131711105377117401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_68ff5424b4804852
  have hBridge2 : q11EdgeS003G005082E0AtanP4 = N3.frac (42593692254210742521419888222658460077924864071025300722648981833798598672936748641121) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_3e540c1a206c82a7
  have hBridge3 : q11EdgeS003G005082E0AtanDown = N3.frac (50543831541) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (50543831541 : Int) * (50543831541 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2554678906844986434681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G005082E0AtanDown * q11EdgeS003G005082E0AtanDown) = N3.frac (2554678906844986434681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082E0AtanDown ^ 2) = (q11EdgeS003G005082E0AtanDown * q11EdgeS003G005082E0AtanDown) := pow_two q11EdgeS003G005082E0AtanDown
  have hBridge10 : (q11EdgeS003G005082E0AtanDown ^ 2) = N3.frac (2554678906844986434681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (42593692254210742521419888222658460077924864071025300722648981833798598672936748641121 : Int) * (2554678906844986434681 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (108813207166478865755853902844087674826547480555973125872835134346959493867707320021354784131711105377117401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G005082E0AtanP4 * (q11EdgeS003G005082E0AtanDown ^ 2)) = N3.frac (108813207166478865755853902844087674826547480555973125872835134346959493867707320021354784131711105377117401) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (108813207166478865755853902844087674826547480555973125872835134346959493867707320021354784131711105377117401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (108813207166478865755853902844087674826547480555973125872835134346959493867707320021354784131711105377117401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G005082E0AtanP4 * (q11EdgeS003G005082E0AtanDown ^ 2)) = q11EdgeS003G005082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082E0AtanDown ^ 2) 4 q11EdgeS003G005082E0AtanP4 q11EdgeS003G005082E0AtanP5 q11EdgeS003G005082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_99e879db37b4d3b3 : q11EdgeS003G005082E0AtanP6 = N3.frac (277982805134357272611093726805340001262912667555649327653769659421591300581417192996344827987915954419701960664747226632154984081) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G005082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082E0AtanP6_exact : (q11EdgeS003G005082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G005082E0AtanP6 := by
  have hBridge1 : q11EdgeS003G005082E0AtanP6 = N3.frac (277982805134357272611093726805340001262912667555649327653769659421591300581417192996344827987915954419701960664747226632154984081) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_99e879db37b4d3b3
  have hBridge2 : q11EdgeS003G005082E0AtanP5 = N3.frac (108813207166478865755853902844087674826547480555973125872835134346959493867707320021354784131711105377117401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_68ff5424b4804852
  have hBridge3 : q11EdgeS003G005082E0AtanDown = N3.frac (50543831541) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (50543831541 : Int) * (50543831541 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2554678906844986434681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G005082E0AtanDown * q11EdgeS003G005082E0AtanDown) = N3.frac (2554678906844986434681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082E0AtanDown ^ 2) = (q11EdgeS003G005082E0AtanDown * q11EdgeS003G005082E0AtanDown) := pow_two q11EdgeS003G005082E0AtanDown
  have hBridge10 : (q11EdgeS003G005082E0AtanDown ^ 2) = N3.frac (2554678906844986434681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (108813207166478865755853902844087674826547480555973125872835134346959493867707320021354784131711105377117401 : Int) * (2554678906844986434681 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (277982805134357272611093726805340001262912667555649327653769659421591300581417192996344827987915954419701960664747226632154984081 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G005082E0AtanP5 * (q11EdgeS003G005082E0AtanDown ^ 2)) = N3.frac (277982805134357272611093726805340001262912667555649327653769659421591300581417192996344827987915954419701960664747226632154984081) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (277982805134357272611093726805340001262912667555649327653769659421591300581417192996344827987915954419701960664747226632154984081 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (277982805134357272611093726805340001262912667555649327653769659421591300581417192996344827987915954419701960664747226632154984081 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G005082E0AtanP5 * (q11EdgeS003G005082E0AtanDown ^ 2)) = q11EdgeS003G005082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082E0AtanDown ^ 2) 5 q11EdgeS003G005082E0AtanP5 q11EdgeS003G005082E0AtanP6 q11EdgeS003G005082E0AtanP5_exact hBridge19
def q11EdgeS003G005082E0AtanSeries : QI := ⟨((27465845678354212417269115976339123084424735507984158401224619347959671547214500376451803654594212119045433352535689443594302203546816216241341241625290413 : Rat) / (715 * 2 ^ 507)), ((27465845678628225019111955619547632625845470792642344527611914709304286054809670373339998838503337504548617451260329123691994355244781048464496669049084243 : Rat) / (715 * 2 ^ 507))⟩
def q11EdgeS003G005082E0AtanShifted : QI := ⟨((27465845678354212417269115976339123084424735507984158401224619347959671547214500376451803654594212119045433352535689443594302203546816216241341241625290413 : Rat) / (715 * 2 ^ 507)), ((27465845678628225019111955619547632625845470792642344527611914709304286054809670373339998838503337504548617451260329123691994355244781048464496669049084243 : Rat) / (715 * 2 ^ 507))⟩
def q11EdgeS003G005082E0AtanPositive : QI := ⟨((8451737035925685911076060291967303917730848930569723913058571815931162739073559255999185376312663228811955357460098032286052931349023448419670691711951004874414322037817 : Rat) / (13637542724609375 * 2 ^ 507)), ((8451737035930912286719613895814460138379400316257103664234292617506135291473437264401608968100838896800117750896014425993517872342422807564205246079382473568361220197319 : Rat) / (13637542724609375 * 2 ^ 507))⟩
def q11EdgeS003G005082E0AtanValue : QI := ⟨((1626304549267 : Rat) / 1099511627776), ((1626304549269 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_18b0558a14467cb9 : q11EdgeS003G005082E0AtanSeries.lo = N3.frac (27465845678354212417269115976339123084424735507984158401224619347959671547214500376451803654594212119045433352535689443594302203546816216241341241625290413) (((715 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G005082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_01effc21e58169b5 : q11EdgeS003G005082E0AtanSeries.hi = N3.frac (27465845678628225019111955619547632625845470792642344527611914709304286054809670373339998838503337504548617451260329123691994355244781048464496669049084243) (((715 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G005082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082E0AtanSeries_exact : atser q11EdgeS003G005082E0AtanRatio = q11EdgeS003G005082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G005082E0AtanRatio q11EdgeS003G005082E0AtanDown q11EdgeS003G005082E0AtanUp q11EdgeS003G005082E0AtanH0 q11EdgeS003G005082E0AtanP6 q11EdgeS003G005082E0AtanSeries
    q11EdgeS003G005082E0AtanDown_exact q11EdgeS003G005082E0AtanUp_exact q11EdgeS003G005082E0AtanH0_exact q11EdgeS003G005082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G005082E0AtanDown = N3.frac (50543831541) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G005082E0AtanUp = N3.frac (101087663083) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G005082E0AtanH0 = N3.frac (138306248167862577796931961509627433806689313974486398373538427443837306109161307636834633610125308281975300951686072259) (((55 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_bc7e6b5fd1189f08
  have hBridge7 : q11EdgeS003G005082E0AtanP6 = N3.frac (277982805134357272611093726805340001262912667555649327653769659421591300581417192996344827987915954419701960664747226632154984081) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_99e879db37b4d3b3
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (50543831541 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50543831541 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G005082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (50543831541 : Int) * (138306248167862577796931961509627433806689313974486398373538427443837306109161307636834633610125308281975300951686072259 : Int) * (((55 * 2 ^ 429 : Nat) : Int) : Int) = (6990527708464186022206135969181305063997433044451297691387942668811364038592699289991446527664630253704851738024797816174849321119 : Int) * 549755813888 * ((55 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G005082E0AtanDown * q11EdgeS003G005082E0AtanH0) = N3.frac (6990527708464186022206135969181305063997433044451297691387942668811364038592699289991446527664630253704851738024797816174849321119) (((55 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (50543831541 : Int) * (277982805134357272611093726805340001262912667555649327653769659421591300581417192996344827987915954419701960664747226632154984081 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (14050316074005583858163334535410981123061385119927675859802046439421854194738245957848338014567845983855650311266392200242590289193600698821 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G005082E0AtanDown * q11EdgeS003G005082E0AtanP6) = N3.frac (14050316074005583858163334535410981123061385119927675859802046439421854194738245957848338014567845983855650311266392200242590289193600698821) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (14050316074005583858163334535410981123061385119927675859802046439421854194738245957848338014567845983855650311266392200242590289193600698821 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (14050316074005583858163334535410981123061385119927675859802046439421854194738245957848338014567845983855650311266392200242590289193600698821 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G005082E0AtanDown * q11EdgeS003G005082E0AtanP6) / (13 : Rat)) = N3.frac (14050316074005583858163334535410981123061385119927675859802046439421854194738245957848338014567845983855650311266392200242590289193600698821) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((55 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : ((6990527708464186022206135969181305063997433044451297691387942668811364038592699289991446527664630253704851738024797816174849321119 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (14050316074005583858163334535410981123061385119927675859802046439421854194738245957848338014567845983855650311266392200242590289193600698821 : Int) * ((55 * 2 ^ 429 : Nat) : Int)) * (((715 * 2 ^ 507 : Nat) : Int) : Int) = (27465845678354212417269115976339123084424735507984158401224619347959671547214500376451803654594212119045433352535689443594302203546816216241341241625290413 : Int) * ((55 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G005082E0AtanDown * q11EdgeS003G005082E0AtanH0) - ((q11EdgeS003G005082E0AtanDown * q11EdgeS003G005082E0AtanP6) / (13 : Rat))) = N3.frac (27465845678354212417269115976339123084424735507984158401224619347959671547214500376451803654594212119045433352535689443594302203546816216241341241625290413) (((715 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((55 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt37 : ((6990527708464186022206135969181305063997433044451297691387942668811364038592699289991446527664630253704851738024797816174849321119 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (14050316074005583858163334535410981123061385119927675859802046439421854194738245957848338014567845983855650311266392200242590289193600698821 : Int) * ((55 * 2 ^ 429 : Nat) : Int)) * (((715 * 2 ^ 507 : Nat) : Int) : Int) = (27465845678355757952037256590563521051223630715907695153587811392304249772322836780413224861649575436227035815593913565128541506688842901173152537702160723 : Int) * ((55 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G005082E0AtanDown * q11EdgeS003G005082E0AtanH0) + ((q11EdgeS003G005082E0AtanDown * q11EdgeS003G005082E0AtanP6) / (13 : Rat))) = N3.frac (27465845678355757952037256590563521051223630715907695153587811392304249772322836780413224861649575436227035815593913565128541506688842901173152537702160723) (((715 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((101087663083 : Int) * 549755813888 - (50543831541 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS003G005082E0AtanUp - q11EdgeS003G005082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt47 : ((27465845678355757952037256590563521051223630715907695153587811392304249772322836780413224861649575436227035815593913565128541506688842901173152537702160723 : Int) * 1099511627776 + (1 : Int) * ((715 * 2 ^ 507 : Nat) : Int)) * (((715 * 2 ^ 507 : Nat) : Int) : Int) = (27465845678628225019111955619547632625845470792642344527611914709304286054809670373339998838503337504548617451260329123691994355244781048464496669049084243 : Int) * ((715 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G005082E0AtanDown * q11EdgeS003G005082E0AtanH0) + ((q11EdgeS003G005082E0AtanDown * q11EdgeS003G005082E0AtanP6) / (13 : Rat))) + (q11EdgeS003G005082E0AtanUp - q11EdgeS003G005082E0AtanDown)) = N3.frac (27465845678628225019111955619547632625845470792642344527611914709304286054809670373339998838503337504548617451260329123691994355244781048464496669049084243) (((715 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G005082E0AtanSeries.lo = N3.frac (27465845678354212417269115976339123084424735507984158401224619347959671547214500376451803654594212119045433352535689443594302203546816216241341241625290413) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_18b0558a14467cb9
  have hBridge52 : q11EdgeS003G005082E0AtanSeries.hi = N3.frac (27465845678628225019111955619547632625845470792642344527611914709304286054809670373339998838503337504548617451260329123691994355244781048464496669049084243) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_01effc21e58169b5
  have hInt53 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt54 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt55 : (27465845678354212417269115976339123084424735507984158401224619347959671547214500376451803654594212119045433352535689443594302203546816216241341241625290413 : Int) * ((715 * 2 ^ 507 : Nat) : Int) = (27465845678354212417269115976339123084424735507984158401224619347959671547214500376451803654594212119045433352535689443594302203546816216241341241625290413 : Int) * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G005082E0AtanDown * q11EdgeS003G005082E0AtanH0) - ((q11EdgeS003G005082E0AtanDown * q11EdgeS003G005082E0AtanP6) / (13 : Rat))) = q11EdgeS003G005082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt58 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt59 : (27465845678628225019111955619547632625845470792642344527611914709304286054809670373339998838503337504548617451260329123691994355244781048464496669049084243 : Int) * ((715 * 2 ^ 507 : Nat) : Int) = (27465845678628225019111955619547632625845470792642344527611914709304286054809670373339998838503337504548617451260329123691994355244781048464496669049084243 : Int) * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G005082E0AtanDown * q11EdgeS003G005082E0AtanH0) + ((q11EdgeS003G005082E0AtanDown * q11EdgeS003G005082E0AtanP6) / (13 : Rat))) + (q11EdgeS003G005082E0AtanUp - q11EdgeS003G005082E0AtanDown)) = q11EdgeS003G005082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_fab016fdcf29b9d4 : q11EdgeS003G005082E0AtanShifted.lo = N3.frac (27465845678354212417269115976339123084424735507984158401224619347959671547214500376451803654594212119045433352535689443594302203546816216241341241625290413) (((715 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G005082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5f1e0569359880b4 : q11EdgeS003G005082E0AtanShifted.hi = N3.frac (27465845678628225019111955619547632625845470792642344527611914709304286054809670373339998838503337504548617451260329123691994355244781048464496669049084243) (((715 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G005082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082E0AtanShifted_exact : atanS q11EdgeS003G005082E0AtanReduced = q11EdgeS003G005082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G005082E0AtanReduced q11EdgeS003G005082E0AtanRatio q11EdgeS003G005082E0AtanIndex q11EdgeS003G005082E0AtanSeries q11EdgeS003G005082E0AtanShifted
    q11EdgeS003G005082E0AtanIndex_exact q11EdgeS003G005082E0AtanRatio_exact q11EdgeS003G005082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G005082E0AtanSeries.lo = N3.frac (27465845678354212417269115976339123084424735507984158401224619347959671547214500376451803654594212119045433352535689443594302203546816216241341241625290413) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_18b0558a14467cb9
  have hBridge5 : q11EdgeS003G005082E0AtanSeries.hi = N3.frac (27465845678628225019111955619547632625845470792642344527611914709304286054809670373339998838503337504548617451260329123691994355244781048464496669049084243) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_01effc21e58169b5
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt8 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt9 : ((0 : Int) * ((715 * 2 ^ 507 : Nat) : Int) + (27465845678354212417269115976339123084424735507984158401224619347959671547214500376451803654594212119045433352535689443594302203546816216241341241625290413 : Int) * 1) * (((715 * 2 ^ 507 : Nat) : Int) : Int) = (27465845678354212417269115976339123084424735507984158401224619347959671547214500376451803654594212119045433352535689443594302203546816216241341241625290413 : Int) * 1 * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G005082E0AtanSeries.lo) = N3.frac (27465845678354212417269115976339123084424735507984158401224619347959671547214500376451803654594212119045433352535689443594302203546816216241341241625290413) (((715 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt13 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt14 : ((0 : Int) * ((715 * 2 ^ 507 : Nat) : Int) + (27465845678628225019111955619547632625845470792642344527611914709304286054809670373339998838503337504548617451260329123691994355244781048464496669049084243 : Int) * 1) * (((715 * 2 ^ 507 : Nat) : Int) : Int) = (27465845678628225019111955619547632625845470792642344527611914709304286054809670373339998838503337504548617451260329123691994355244781048464496669049084243 : Int) * 1 * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G005082E0AtanSeries.hi) = N3.frac (27465845678628225019111955619547632625845470792642344527611914709304286054809670373339998838503337504548617451260329123691994355244781048464496669049084243) (((715 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G005082E0AtanShifted.lo = N3.frac (27465845678354212417269115976339123084424735507984158401224619347959671547214500376451803654594212119045433352535689443594302203546816216241341241625290413) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fab016fdcf29b9d4
  have hBridge17 : q11EdgeS003G005082E0AtanShifted.hi = N3.frac (27465845678628225019111955619547632625845470792642344527611914709304286054809670373339998838503337504548617451260329123691994355244781048464496669049084243) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5f1e0569359880b4
  have hInt18 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt19 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt20 : (27465845678354212417269115976339123084424735507984158401224619347959671547214500376451803654594212119045433352535689443594302203546816216241341241625290413 : Int) * ((715 * 2 ^ 507 : Nat) : Int) = (27465845678354212417269115976339123084424735507984158401224619347959671547214500376451803654594212119045433352535689443594302203546816216241341241625290413 : Int) * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G005082E0AtanSeries.lo) = q11EdgeS003G005082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt23 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt24 : (27465845678628225019111955619547632625845470792642344527611914709304286054809670373339998838503337504548617451260329123691994355244781048464496669049084243 : Int) * ((715 * 2 ^ 507 : Nat) : Int) = (27465845678628225019111955619547632625845470792642344527611914709304286054809670373339998838503337504548617451260329123691994355244781048464496669049084243 : Int) * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G005082E0AtanSeries.hi) = q11EdgeS003G005082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G005082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_791d690e58d0f017 : q11EdgeS003G005082E0AtanPositive.lo = N3.frac (8451737035925685911076060291967303917730848930569723913058571815931162739073559255999185376312663228811955357460098032286052931349023448419670691711951004874414322037817) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G005082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_197adf132d1ed1d8 : q11EdgeS003G005082E0AtanPositive.hi = N3.frac (8451737035930912286719613895814460138379400316257103664234292617506135291473437264401608968100838896800117750896014425993517872342422807564205246079382473568361220197319) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G005082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082E0AtanPositive_exact : atanP q11EdgeS003G005082E0AtanMagnitude = q11EdgeS003G005082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G005082E0AtanMagnitude q11EdgeS003G005082E0AtanReduced q11EdgeS003G005082E0AtanShifted q11EdgeS003G005082E0AtanPositive
    q11EdgeS003G005082E0AtanReduced_exact q11EdgeS003G005082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G005082E0AtanMagnitude = N3.frac (120249984260451965489) (11055626505000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (11055626505000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11055626504999999999 rfl
  have hInt7 : (1 : Int) * 11055626505000000000 < (120249984260451965489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 109194357755451965488 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G005082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G005082E0AtanShifted.lo = N3.frac (27465845678354212417269115976339123084424735507984158401224619347959671547214500376451803654594212119045433352535689443594302203546816216241341241625290413) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fab016fdcf29b9d4
  have hBridge24 : q11EdgeS003G005082E0AtanShifted.hi = N3.frac (27465845678628225019111955619547632625845470792642344527611914709304286054809670373339998838503337504548617451260329123691994355244781048464496669049084243) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5f1e0569359880b4
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt33 : ((157079632679489661923 : Int) * ((715 * 2 ^ 507 : Nat) : Int) - (27465845678628225019111955619547632625845470792642344527611914709304286054809670373339998838503337504548617451260329123691994355244781048464496669049084243 : Int) * 100000000000000000000) * (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) = (8451737035925685911076060291967303917730848930569723913058571815931162739073559255999185376312663228811955357460098032286052931349023448419670691711951004874414322037817 : Int) * 100000000000000000000 * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G005082E0AtanShifted.hi) = N3.frac (8451737035925685911076060291967303917730848930569723913058571815931162739073559255999185376312663228811955357460098032286052931349023448419670691711951004874414322037817) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt42 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt43 : ((314159265358979323847 : Int) * ((715 * 2 ^ 507 : Nat) : Int) - (27465845678354212417269115976339123084424735507984158401224619347959671547214500376451803654594212119045433352535689443594302203546816216241341241625290413 : Int) * 200000000000000000000) * (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) = (8451737035930912286719613895814460138379400316257103664234292617506135291473437264401608968100838896800117750896014425993517872342422807564205246079382473568361220197319 : Int) * 200000000000000000000 * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G005082E0AtanShifted.lo) = N3.frac (8451737035930912286719613895814460138379400316257103664234292617506135291473437264401608968100838896800117750896014425993517872342422807564205246079382473568361220197319) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G005082E0AtanPositive.lo = N3.frac (8451737035925685911076060291967303917730848930569723913058571815931162739073559255999185376312663228811955357460098032286052931349023448419670691711951004874414322037817) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_791d690e58d0f017
  have hBridge46 : q11EdgeS003G005082E0AtanPositive.hi = N3.frac (8451737035930912286719613895814460138379400316257103664234292617506135291473437264401608968100838896800117750896014425993517872342422807564205246079382473568361220197319) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_197adf132d1ed1d8
  have hInt47 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt48 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt49 : (8451737035925685911076060291967303917730848930569723913058571815931162739073559255999185376312663228811955357460098032286052931349023448419670691711951004874414322037817 : Int) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) = (8451737035925685911076060291967303917730848930569723913058571815931162739073559255999185376312663228811955357460098032286052931349023448419670691711951004874414322037817 : Int) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G005082E0AtanShifted.hi) = q11EdgeS003G005082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt52 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt53 : (8451737035930912286719613895814460138379400316257103664234292617506135291473437264401608968100838896800117750896014425993517872342422807564205246079382473568361220197319 : Int) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) = (8451737035930912286719613895814460138379400316257103664234292617506135291473437264401608968100838896800117750896014425993517872342422807564205246079382473568361220197319 : Int) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G005082E0AtanShifted.lo) = q11EdgeS003G005082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G005082E0AtanValue_exact : atanI q11EdgeS003G005082E0AtanArgument = q11EdgeS003G005082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G005082E0AtanArgument q11EdgeS003G005082E0AtanMagnitude q11EdgeS003G005082E0AtanPositive q11EdgeS003G005082E0AtanValue
    q11EdgeS003G005082E0AtanMagnitude_exact q11EdgeS003G005082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G005082E0AtanArgument = N3.frac (120249984260451965489) (11055626505000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (11055626505000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11055626504999999999 rfl
  have hInt7 : (0 : Int) * 11055626505000000000 ≤ (120249984260451965489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 120249984260451965489 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G005082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G005082E0AtanPositive.lo = N3.frac (8451737035925685911076060291967303917730848930569723913058571815931162739073559255999185376312663228811955357460098032286052931349023448419670691711951004874414322037817) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_791d690e58d0f017
  have hBridge10 : q11EdgeS003G005082E0AtanPositive.hi = N3.frac (8451737035930912286719613895814460138379400316257103664234292617506135291473437264401608968100838896800117750896014425993517872342422807564205246079382473568361220197319) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_197adf132d1ed1d8
  have hInt11 : 0 < ((13637542724609375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt12 : (1626304549267 : Int) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) ≤ (8451737035925685911076060291967303917730848930569723913058571815931162739073559255999185376312663228811955357460098032286052931349023448419670691711951004874414322037817 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2532121099609709020417814405085691170015635473833656544301999614140334890286662814371711596031983613939775179782859472370791596920772197749400626469401678447639099604992 rfl
  have hInt13 : (8451737035925685911076060291967303917730848930569723913058571815931162739073559255999185376312663228811955357460098032286052931349023448419670691711951004874414322037817 : Int) * 1099511627776 < ((1626304549267 : Int)+1) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3181927446888683159903061164327720436026598566500306650230601284757945540449036176696496695015432090071172034941763210177036377762597079675232911680998321552360900395007 rfl
  have hBridge14 : (rdn q11EdgeS003G005082E0AtanPositive.lo) = N3.frac (1626304549267) 1099511627776 := root129_rdn_cert (1626304549267 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((13637542724609375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt16 : ((1626304549269 : Int)-1) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) < (8451737035930912286719613895814460138379400316257103664234292617506135291473437264401608968100838896800117750896014425993517872342422807564205246079382473568361220197319 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2564533344323779367194730909525236057484700308978321699570974306953378741924732493785078604085136215681399552596697623927283466879821646738111232126940431907781601132543 rfl
  have hInt17 : (8451737035930912286719613895814460138379400316257103664234292617506135291473437264401608968100838896800117750896014425993517872342422807564205246079382473568361220197319 : Int) * 1099511627776 ≤ (1626304549269 : Int) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3149515202174612813126144659888175548557533731355641494961626591944901688810966497283129686962279488329547662127925058620544507803547630686522306023459568092218398867456 rfl
  have hBridge18 : (rup q11EdgeS003G005082E0AtanPositive.hi) = N3.frac (1626304549269) 1099511627776 := root129_rup_cert (1626304549269 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G005082E0AtanValue.lo = N3.frac (1626304549267) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G005082E0AtanValue.hi = N3.frac (1626304549269) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1626304549267 : Int) * 1099511627776 = (1626304549267 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G005082E0AtanPositive.lo) = q11EdgeS003G005082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1626304549269 : Int) * 1099511627776 = (1626304549269 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G005082E0AtanPositive.hi) = q11EdgeS003G005082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G005082E0 : EV := ⟨⟨((22181374627 : Rat) / 1099511627776), ((22181375015 : Rat) / 1099511627776)⟩, ⟨((959300323773 : Rat) / 1099511627776), ((959300323935 : Rat) / 1099511627776)⟩, ⟨((1626304549267 : Rat) / 1099511627776), ((1626304549269 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G005082E0AtU_exact : edge q11EdgeS003G005082E0U q11EdgeS003G005082Y = q11EdgeS003G005082E0 := by
  refine q11Edge082_exact q11EdgeS003G005082E0U q11EdgeS003G005082Y q11EdgeS003G005082E0LogArgument q11EdgeS003G005082E0AtanArgument q11EdgeS003G005082E0LogValue q11EdgeS003G005082E0AtanValue q11EdgeS003G005082E0
    q11EdgeS003G005082E0LogArgument_exact q11EdgeS003G005082E0AtanArgument_exact q11EdgeS003G005082E0LogValue_exact q11EdgeS003G005082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G005082E0U = N3.frac (120249984260451965489) (50466150063568805000) := rfl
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
  have hInt18 : (0 : Int) * 50466150063568805000 ≤ (120249984260451965489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 120249984260451965489 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G005082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (10093230012713761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10093230012713760 rfl
  have hInt22 : (0 : Int) * 10093230012713761 ≤ (2211125301000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2211125301000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G005082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G005082E0LogValue.lo = N3.frac (959300323773) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G005082E0LogValue.hi = N3.frac (959300323935) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (959300323773 : Int) * (1099511627776 : Int) = (959300323773 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082E0LogValue.lo) = N3.frac (959300323773) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (959300323935 : Int) * (1099511627776 : Int) = (959300323935 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082E0LogValue.hi) = N3.frac (959300323935) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G005082E0AtanValue.lo = N3.frac (1626304549267) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G005082E0AtanValue.hi = N3.frac (1626304549269) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((959300323773 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-140211304003 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082E0LogValue.lo) - (1 : Rat)) = N3.frac (-140211304003) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (50466150063568805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (55488118803982422661325127680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (120249984260451965489 : Int) * (-140211304003 : Int) * (55488118803982422661325127680000 : Int) = (-16860407099498195663357043552467 : Int) * 50466150063568805000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G005082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082E0LogValue.lo) - (1 : Rat))) = N3.frac (-16860407099498195663357043552467) (55488118803982422661325127680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (10093230012713761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (173400371262445070816641024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2211125301000000 : Int) * (1626304549267 : Int) * (173400371262445070816641024 : Int) = (56186924000244761005734375 : Int) * 10093230012713761 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G005082Y * q11EdgeS003G005082E0AtanValue.lo) = N3.frac (56186924000244761005734375) (173400371262445070816641024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (55488118803982422661325127680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (173400371262445070816641024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (55488118803982422661325127680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-16860407099498195663357043552467 : Int) * 173400371262445070816641024 + (56186924000244761005734375 : Int) * 55488118803982422661325127680000) * (55488118803982422661325127680000 : Int) = (1119408580580127858477956447533 : Int) * 55488118803982422661325127680000 * 173400371262445070816641024 := rfl
  have hBridge57 : ((q11EdgeS003G005082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS003G005082Y * q11EdgeS003G005082E0AtanValue.lo)) = N3.frac (1119408580580127858477956447533) (55488118803982422661325127680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((959300323935 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-140211303841 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082E0LogValue.hi) - (1 : Rat)) = N3.frac (-140211303841) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (50466150063568805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (55488118803982422661325127680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (120249984260451965489 : Int) * (-140211303841 : Int) * (55488118803982422661325127680000 : Int) = (-16860407080017698213163825143249 : Int) * 50466150063568805000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G005082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082E0LogValue.hi) - (1 : Rat))) = N3.frac (-16860407080017698213163825143249) (55488118803982422661325127680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (10093230012713761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (173400371262445070816641024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2211125301000000 : Int) * (1626304549269 : Int) * (173400371262445070816641024 : Int) = (56186924000313858671390625 : Int) * 10093230012713761 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G005082Y * q11EdgeS003G005082E0AtanValue.hi) = N3.frac (56186924000313858671390625) (173400371262445070816641024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (55488118803982422661325127680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (173400371262445070816641024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (55488118803982422661325127680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-16860407080017698213163825143249 : Int) * 173400371262445070816641024 + (56186924000313858671390625 : Int) * 55488118803982422661325127680000) * (55488118803982422661325127680000 : Int) = (1119408600082736561681174856751 : Int) * 55488118803982422661325127680000 * 173400371262445070816641024 := rfl
  have hBridge77 : ((q11EdgeS003G005082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS003G005082Y * q11EdgeS003G005082E0AtanValue.hi)) = N3.frac (1119408600082736561681174856751) (55488118803982422661325127680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (55488118803982422661325127680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (22181374627 : Int) * 55488118803982422661325127680000 ≤ (1119408580580127858477956447533 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41460747499395854122355794116608 rfl
  have hInt80 : (1119408580580127858477956447533 : Int) * 1099511627776 < ((22181374627 : Int)+1) * 55488118803982422661325127680000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14027371304586568538969333563391 rfl
  have hBridge81 : (rdn ((q11EdgeS003G005082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS003G005082Y * q11EdgeS003G005082E0AtanValue.lo))) = N3.frac (22181374627) 1099511627776 := root129_rdn_cert (22181374627 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (55488118803982422661325127680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((22181375015 : Int)-1) * 55488118803982422661325127680000 < (1119408600082736561681174856751 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10903811495553422630863845195775 rfl
  have hInt84 : (1119408600082736561681174856751 : Int) * 1099511627776 ≤ (22181375015 : Int) * 55488118803982422661325127680000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44584307308429000030461282484224 rfl
  have hBridge85 : (rup ((q11EdgeS003G005082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS003G005082Y * q11EdgeS003G005082E0AtanValue.hi))) = N3.frac (22181375015) 1099511627776 := root129_rup_cert (22181375015 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G005082E0.g.lo = N3.frac (22181374627) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (22181374627 : Int) * 1099511627776 = (22181374627 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G005082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS003G005082Y * q11EdgeS003G005082E0AtanValue.lo))) = q11EdgeS003G005082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G005082E0.g.hi = N3.frac (22181375015) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (22181375015 : Int) * 1099511627776 = (22181375015 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G005082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS003G005082Y * q11EdgeS003G005082E0AtanValue.hi))) = q11EdgeS003G005082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G005082E0.l.lo = N3.frac (959300323773) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (959300323773 : Int) * 1099511627776 = (959300323773 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082E0LogValue.lo) = q11EdgeS003G005082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G005082E0.l.hi = N3.frac (959300323935) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (959300323935 : Int) * 1099511627776 = (959300323935 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082E0LogValue.hi) = q11EdgeS003G005082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G005082E0.a.lo = N3.frac (1626304549267) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1626304549267 : Int) * 1099511627776 = (1626304549267 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G005082E0AtanValue.lo = q11EdgeS003G005082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G005082E0.a.hi = N3.frac (1626304549269) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1626304549269 : Int) * 1099511627776 = (1626304549269 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G005082E0AtanValue.hi = q11EdgeS003G005082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G005082E0_exact : edge (q11EdgeS003G005082X) q11EdgeS003G005082Y = q11EdgeS003G005082E0 := by
  rw [q11EdgeS003G005082E0U_exact]
  exact q11EdgeS003G005082E0AtU_exact

end Li2Lean.P0.Q11Data
end
