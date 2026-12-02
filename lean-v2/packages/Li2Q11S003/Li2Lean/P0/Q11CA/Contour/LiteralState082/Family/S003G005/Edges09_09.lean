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
def q11EdgeS003G005082F00U : Rat := ((145483059292236367989 : Rat) / 50466150063568805000)
def q11EdgeS003G005082F00LogArgument : Rat := ((21287547418446421132605891477402223904121 : Rat) / 2546832302238645700942492969128025000000)
def q11EdgeS003G005082F00AtanArgument : Rat := ((6927764728201731809 : Rat) / 526458405000000000)
theorem q11EdgeS003G005082F00U_exact : q11EdgeS003G005082X + frequencyEdge 0 = q11EdgeS003G005082F00U := by
  have hBridge1 : q11EdgeS003G005082X = N3.frac (120249984260451965489) (50466150063568805000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (50466150063568805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (50466150063568805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((120249984260451965489 : Int) * 2 + (1 : Int) * 50466150063568805000) * (50466150063568805000 : Int) = (145483059292236367989 : Int) * 50466150063568805000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G005082X + frequencyEdge 0) = N3.frac (145483059292236367989) (50466150063568805000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G005082F00U = N3.frac (145483059292236367989) (50466150063568805000) := rfl
  have hInt9 : (50466150063568805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (50466150063568805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (145483059292236367989 : Int) * 50466150063568805000 = (145483059292236367989 : Int) * 50466150063568805000 := rfl
  have hBridge12 : (q11EdgeS003G005082X + frequencyEdge 0) = q11EdgeS003G005082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G005082F00LogArgument_exact : q11EdgeS003G005082F00U ^ 2 + q11EdgeS003G005082Y ^ 2 = q11EdgeS003G005082F00LogArgument := by
  have hBridge1 : q11EdgeS003G005082F00U = N3.frac (145483059292236367989) (50466150063568805000) := rfl
  have hInt2 : (50466150063568805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (50466150063568805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2546832302238645700942492969128025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (145483059292236367989 : Int) * (145483059292236367989 : Int) * (2546832302238645700942492969128025000000 : Int) = (21165320541028362617580891477402223904121 : Int) * 50466150063568805000 * 50466150063568805000 := rfl
  have hBridge6 : (q11EdgeS003G005082F00U * q11EdgeS003G005082F00U) = N3.frac (21165320541028362617580891477402223904121) (2546832302238645700942492969128025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082F00U ^ 2) = (q11EdgeS003G005082F00U * q11EdgeS003G005082F00U) := pow_two q11EdgeS003G005082F00U
  have hBridge8 : (q11EdgeS003G005082F00U ^ 2) = N3.frac (21165320541028362617580891477402223904121) (2546832302238645700942492969128025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((21165320541028362617580891477402223904121 : Int) * 101873292089545828037699718765121 + (4889075096722340601000000000000 : Int) * 2546832302238645700942492969128025000000) * (2546832302238645700942492969128025000000 : Int) = (21287547418446421132605891477402223904121 : Int) * 2546832302238645700942492969128025000000 * 101873292089545828037699718765121 := rfl
  have hBridge21 : ((q11EdgeS003G005082F00U ^ 2) + (q11EdgeS003G005082Y ^ 2)) = N3.frac (21287547418446421132605891477402223904121) (2546832302238645700942492969128025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G005082F00LogArgument = N3.frac (21287547418446421132605891477402223904121) (2546832302238645700942492969128025000000) := rfl
  have hInt23 : (2546832302238645700942492969128025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2546832302238645700942492969128025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (21287547418446421132605891477402223904121 : Int) * 2546832302238645700942492969128025000000 = (21287547418446421132605891477402223904121 : Int) * 2546832302238645700942492969128025000000 := rfl
  have hBridge26 : ((q11EdgeS003G005082F00U ^ 2) + (q11EdgeS003G005082Y ^ 2)) = q11EdgeS003G005082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G005082F00AtanArgument_exact : q11EdgeS003G005082F00U / q11EdgeS003G005082Y = q11EdgeS003G005082F00AtanArgument := by
  have hBridge1 : q11EdgeS003G005082F00U = N3.frac (145483059292236367989) (50466150063568805000) := rfl
  have hBridge2 : q11EdgeS003G005082Y = N3.frac (2211125301000000) (10093230012713761) := rfl
  have hInt3 : (50466150063568805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (10093230012713761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (526458405000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2211125301000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (145483059292236367989 : Int) * 10093230012713761 * (526458405000000000 : Int) = (6927764728201731809 : Int) * 50466150063568805000 * (2211125301000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G005082F00U / q11EdgeS003G005082Y) = N3.frac (6927764728201731809) (526458405000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G005082F00AtanArgument = N3.frac (6927764728201731809) (526458405000000000) := rfl
  have hInt10 : (526458405000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (526458405000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6927764728201731809 : Int) * 526458405000000000 = (6927764728201731809 : Int) * 526458405000000000 := rfl
  have hBridge13 : (q11EdgeS003G005082F00U / q11EdgeS003G005082Y) = q11EdgeS003G005082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G005082F00LogK : Int := 3
def q11EdgeS003G005082F00LogDown : Rat := ((1148775377399 : Rat) / 1099511627776)
def q11EdgeS003G005082F00LogUp : Rat := ((143596922175 : Rat) / 137438953472)
def q11EdgeS003G005082F00LogY : Rat := ((49263749623 : Rat) / 2248287005175)
theorem q11EdgeS003G005082F00LogK_exact : logRed q11EdgeS003G005082F00LogArgument = q11EdgeS003G005082F00LogK := by
  have hBridge1 : q11EdgeS003G005082F00LogArgument = N3.frac (21287547418446421132605891477402223904121) (2546832302238645700942492969128025000000) := rfl
  have hInt2 : (2546832302238645700942492969128025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (894207841124532612916200442137915702281 : Int) * 21287547418446421132605891477402223904121 + (-7474183440799397388654053984931729172373 : Int) * 2546832302238645700942492969128025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G005082F00LogArgument.num = (21287547418446421132605891477402223904121 : Int) ∧ q11EdgeS003G005082F00LogArgument.den = (2546832302238645700942492969128025000000 : Nat) := N3.canonical hInt2 (894207841124532612916200442137915702281) (-7474183440799397388654053984931729172373) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 133 ≤ 21287547418446421132605891477402223904121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (21287547418446421132605891477402223904121 : Nat) < 2 ^ (133 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 21287547418446421132605891477402223904121 = 133 := N3.log2 hInt5 hInt6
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
  have hInt21 : (21287547418446421132605891477402223904121 : Int) * 1 * (20374658417909165607539943753024200000000 : Int) = (21287547418446421132605891477402223904121 : Int) * 2546832302238645700942492969128025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS003G005082F00LogArgument / pow2z (3 : Int)) = N3.frac (21287547418446421132605891477402223904121) (20374658417909165607539943753024200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (21287547418446421132605891477402223904121 : Int) * 3 ≤ (4 : Int) * 20374658417909165607539943753024200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17635991416297399032342100579890128287637 rfl
  have hBridge42 : (q11EdgeS003G005082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (20374658417909165607539943753024200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20374658417909165607539943753024199999999 rfl
  have hInt45 : (2 : Int) * 20374658417909165607539943753024200000000 ≤ (21287547418446421132605891477402223904121 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23113325419520932182737786926158271712363 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G005082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (133 : Int) - 130 = 3 := rfl
  have he : (Nat.log2 q11EdgeS003G005082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G005082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 21287547418446421132605891477402223904121 : Int) - (Nat.log2 2546832302238645700942492969128025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G005082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS003G005082F00LogDown_exact : rdn (q11EdgeS003G005082F00LogArgument / pow2z q11EdgeS003G005082F00LogK) = q11EdgeS003G005082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G005082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G005082F00LogK]
  have hBridge8 : pow2z q11EdgeS003G005082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082F00LogArgument = N3.frac (21287547418446421132605891477402223904121) (2546832302238645700942492969128025000000) := rfl
  have hInt10 : (2546832302238645700942492969128025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (20374658417909165607539943753024200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (21287547418446421132605891477402223904121 : Int) * 1 * (20374658417909165607539943753024200000000 : Int) = (21287547418446421132605891477402223904121 : Int) * 2546832302238645700942492969128025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G005082F00LogArgument / pow2z q11EdgeS003G005082F00LogK) = N3.frac (21287547418446421132605891477402223904121) (20374658417909165607539943753024200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (20374658417909165607539943753024200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1148775377399 : Int) * 20374658417909165607539943753024200000000 ≤ (21287547418446421132605891477402223904121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5497127250219282158516922122442664464896 rfl
  have hInt18 : (21287547418446421132605891477402223904121 : Int) * 1099511627776 < ((1148775377399 : Int)+1) * 20374658417909165607539943753024200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14877531167689883449023021630581535535103 rfl
  have hBridge19 : (rdn (q11EdgeS003G005082F00LogArgument / pow2z q11EdgeS003G005082F00LogK)) = N3.frac (1148775377399) 1099511627776 := root129_rdn_cert (1148775377399 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G005082F00LogDown = N3.frac (1148775377399) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1148775377399 : Int) * 1099511627776 = (1148775377399 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G005082F00LogArgument / pow2z q11EdgeS003G005082F00LogK)) = q11EdgeS003G005082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G005082F00LogUp_exact : rup (q11EdgeS003G005082F00LogArgument / pow2z q11EdgeS003G005082F00LogK) = q11EdgeS003G005082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G005082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G005082F00LogK]
  have hBridge8 : pow2z q11EdgeS003G005082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082F00LogArgument = N3.frac (21287547418446421132605891477402223904121) (2546832302238645700942492969128025000000) := rfl
  have hInt10 : (2546832302238645700942492969128025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (20374658417909165607539943753024200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (21287547418446421132605891477402223904121 : Int) * 1 * (20374658417909165607539943753024200000000 : Int) = (21287547418446421132605891477402223904121 : Int) * 2546832302238645700942492969128025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G005082F00LogArgument / pow2z q11EdgeS003G005082F00LogK) = N3.frac (21287547418446421132605891477402223904121) (20374658417909165607539943753024200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (20374658417909165607539943753024200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1148775377400 : Int)-1) * 20374658417909165607539943753024200000000 < (21287547418446421132605891477402223904121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5497127250219282158516922122442664464895 rfl
  have hInt18 : (21287547418446421132605891477402223904121 : Int) * 1099511627776 ≤ (1148775377400 : Int) * 20374658417909165607539943753024200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14877531167689883449023021630581535535104 rfl
  have hBridge19 : (rup (q11EdgeS003G005082F00LogArgument / pow2z q11EdgeS003G005082F00LogK)) = N3.frac (1148775377400) 1099511627776 := root129_rup_cert (1148775377400 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G005082F00LogUp = N3.frac (143596922175) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1148775377400 : Int) * 137438953472 = (143596922175 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G005082F00LogArgument / pow2z q11EdgeS003G005082F00LogK)) = q11EdgeS003G005082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G005082F00LogY_exact : logCoordinate q11EdgeS003G005082F00LogDown = q11EdgeS003G005082F00LogY := by
  have hBridge1 : q11EdgeS003G005082F00LogDown = N3.frac (1148775377399) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1148775377399 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (49263749623 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G005082F00LogDown - (1 : Rat)) = N3.frac (49263749623) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1148775377399 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2248287005175 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G005082F00LogDown + (1 : Rat)) = N3.frac (2248287005175) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2248287005175 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2248287005175 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (49263749623 : Int) * 1099511627776 * (2248287005175 : Int) = (49263749623 : Int) * 1099511627776 * (2248287005175 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G005082F00LogDown - (1 : Rat)) / (q11EdgeS003G005082F00LogDown + (1 : Rat))) = N3.frac (49263749623) (2248287005175) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G005082F00LogDown = ((q11EdgeS003G005082F00LogDown - (1 : Rat)) / (q11EdgeS003G005082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G005082F00LogDown = N3.frac (49263749623) (2248287005175) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G005082F00LogY = N3.frac (49263749623) (2248287005175) := rfl
  have hInt23 : (2248287005175 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2248287005175 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49263749623 : Int) * 2248287005175 = (49263749623 : Int) * 2248287005175 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G005082F00LogDown = q11EdgeS003G005082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G005082F00LogH0 : Rat := ((7701295854914959703819438483087225461977218287546178840777435786462632329844531105950916016852687244113014627927290759845596 : Rat) / 7700063177056520517547706411214208751854446410407084147705410771754859073942604560617108100910652409815649183368682861328125)
def q11EdgeS003G005082F00LogH1 : Rat := ((507919242712957503085735840693076778004580227760986388646790174215084922893643561790607982808452399 : Rat) / 1523318750462788495739170089052655782940953999726008811845154327586978236862023001914225616455078125)
def q11EdgeS003G005082F00LogH2 : Rat := ((60292910884493404553622201325574093663267029197618638034998197090067052256 : Rat) / 301361165766247867870426244263961624169601616005116276875707138862548828125)
def q11EdgeS003G005082F00LogH3 : Rat := ((8520164065968606737907131369432387248142638848439 : Rat) / 59618876354276474153473166807994859625283542578125)
def q11EdgeS003G005082F00LogH4 : Rat := ((187288152482386309556788 : Rat) / 1684931485879590158926875)
def q11EdgeS003G005082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G005082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G005082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G005082F00LogP1 : Rat := ((2426917026917632642129 : Rat) / 5054794457638770476780625)
def q11EdgeS003G005082F00LogP2 : Rat := ((5889926255542721242434519642608649385652641 : Rat) / 25550947008975631780059928631997796982264375390625)
def q11EdgeS003G005082F00LogP3 : Rat := ((14294362316865845645454844335308088060826758306470291625856712689 : Rat) / 129154785328391943373039818970269267501257835430764118661017345226806640625)
def q11EdgeS003G005082F00LogP4 : Rat := ((34691231295731501215217141069617470057698953020839534998885309082004381311977510274881 : Rat) / 652850893055480783888215752451138192688980285596860919362208997537276387226581286534668121337890625)
def q11EdgeS003G005082F00LogP5 : Rat := ((84192739916348627656360519568793768810237587645032436641307676131155756455396917365662553211272297091061649 : Rat) / 3300027075881365936091874176234660893651905604460178920445176045037796745975401954550189186104565318492421078586578369140625)
def q11EdgeS003G005082F00LogP6 : Rat := ((204328794045834306588474535774301120452348798411746375181994175924265667909353673873235039182722524056323639899069815881493610721 : Rat) / 16680958573223006791995533703409888347653560442472342165669634869385895751014205273782850901849101057378736872218769451437459380054533481597900390625)
theorem q11EdgeS003G005082F00LogH6_exact : hsum (q11EdgeS003G005082F00LogY ^ 2) 6 0 = q11EdgeS003G005082F00LogH6 := by
  have hBridge1 : q11EdgeS003G005082F00LogY = N3.frac (49263749623) (2248287005175) := rfl
  have hInt2 : (2248287005175 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2248287005175 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5054794457638770476780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49263749623 : Int) * (49263749623 : Int) * (5054794457638770476780625 : Int) = (2426917026917632642129 : Int) * 2248287005175 * 2248287005175 := rfl
  have hBridge6 : (q11EdgeS003G005082F00LogY * q11EdgeS003G005082F00LogY) = N3.frac (2426917026917632642129) (5054794457638770476780625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082F00LogY ^ 2) = (q11EdgeS003G005082F00LogY * q11EdgeS003G005082F00LogY) := pow_two q11EdgeS003G005082F00LogY
  have hBridge8 : (q11EdgeS003G005082F00LogY ^ 2) = N3.frac (2426917026917632642129) (5054794457638770476780625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G005082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G005082F00LogH5_exact : hsum (q11EdgeS003G005082F00LogY ^ 2) 5 1 = q11EdgeS003G005082F00LogH5 := by
  have hBridge1 : q11EdgeS003G005082F00LogY = N3.frac (49263749623) (2248287005175) := rfl
  have hInt2 : (2248287005175 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2248287005175 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5054794457638770476780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49263749623 : Int) * (49263749623 : Int) * (5054794457638770476780625 : Int) = (2426917026917632642129 : Int) * 2248287005175 * 2248287005175 := rfl
  have hBridge6 : (q11EdgeS003G005082F00LogY * q11EdgeS003G005082F00LogY) = N3.frac (2426917026917632642129) (5054794457638770476780625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082F00LogY ^ 2) = (q11EdgeS003G005082F00LogY * q11EdgeS003G005082F00LogY) := pow_two q11EdgeS003G005082F00LogY
  have hBridge8 : (q11EdgeS003G005082F00LogY ^ 2) = N3.frac (2426917026917632642129) (5054794457638770476780625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G005082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5054794457638770476780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2426917026917632642129 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5054794457638770476780625 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G005082F00LogY ^ 2) * q11EdgeS003G005082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G005082F00LogY ^ 2) * q11EdgeS003G005082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G005082F00LogY ^ 2) * q11EdgeS003G005082F00LogH6)) = q11EdgeS003G005082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G005082F00LogY ^ 2) 5 0 q11EdgeS003G005082F00LogH6 q11EdgeS003G005082F00LogH5 q11EdgeS003G005082F00LogH6_exact hBridge32
theorem q11EdgeS003G005082F00LogH4_exact : hsum (q11EdgeS003G005082F00LogY ^ 2) 4 2 = q11EdgeS003G005082F00LogH4 := by
  have hBridge1 : q11EdgeS003G005082F00LogY = N3.frac (49263749623) (2248287005175) := rfl
  have hInt2 : (2248287005175 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2248287005175 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5054794457638770476780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49263749623 : Int) * (49263749623 : Int) * (5054794457638770476780625 : Int) = (2426917026917632642129 : Int) * 2248287005175 * 2248287005175 := rfl
  have hBridge6 : (q11EdgeS003G005082F00LogY * q11EdgeS003G005082F00LogY) = N3.frac (2426917026917632642129) (5054794457638770476780625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082F00LogY ^ 2) = (q11EdgeS003G005082F00LogY * q11EdgeS003G005082F00LogY) := pow_two q11EdgeS003G005082F00LogY
  have hBridge8 : (q11EdgeS003G005082F00LogY ^ 2) = N3.frac (2426917026917632642129) (5054794457638770476780625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082F00LogH4 = N3.frac (187288152482386309556788) (1684931485879590158926875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G005082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5054794457638770476780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5054794457638770476780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2426917026917632642129 : Int) * (1 : Int) * (5054794457638770476780625 : Int) = (220628820628875694739 : Int) * 5054794457638770476780625 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G005082F00LogY ^ 2) * q11EdgeS003G005082F00LogH5) = N3.frac (220628820628875694739) (5054794457638770476780625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5054794457638770476780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1684931485879590158926875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5054794457638770476780625 + (220628820628875694739 : Int) * 9) * (1684931485879590158926875 : Int) = (187288152482386309556788 : Int) * 9 * 5054794457638770476780625 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G005082F00LogY ^ 2) * q11EdgeS003G005082F00LogH5)) = N3.frac (187288152482386309556788) (1684931485879590158926875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1684931485879590158926875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1684931485879590158926875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (187288152482386309556788 : Int) * 1684931485879590158926875 = (187288152482386309556788 : Int) * 1684931485879590158926875 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G005082F00LogY ^ 2) * q11EdgeS003G005082F00LogH5)) = q11EdgeS003G005082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G005082F00LogY ^ 2) 4 1 q11EdgeS003G005082F00LogH5 q11EdgeS003G005082F00LogH4 q11EdgeS003G005082F00LogH5_exact hBridge32
theorem q11EdgeS003G005082F00LogH3_exact : hsum (q11EdgeS003G005082F00LogY ^ 2) 3 3 = q11EdgeS003G005082F00LogH3 := by
  have hBridge1 : q11EdgeS003G005082F00LogY = N3.frac (49263749623) (2248287005175) := rfl
  have hInt2 : (2248287005175 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2248287005175 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5054794457638770476780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49263749623 : Int) * (49263749623 : Int) * (5054794457638770476780625 : Int) = (2426917026917632642129 : Int) * 2248287005175 * 2248287005175 := rfl
  have hBridge6 : (q11EdgeS003G005082F00LogY * q11EdgeS003G005082F00LogY) = N3.frac (2426917026917632642129) (5054794457638770476780625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082F00LogY ^ 2) = (q11EdgeS003G005082F00LogY * q11EdgeS003G005082F00LogY) := pow_two q11EdgeS003G005082F00LogY
  have hBridge8 : (q11EdgeS003G005082F00LogY ^ 2) = N3.frac (2426917026917632642129) (5054794457638770476780625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082F00LogH3 = N3.frac (8520164065968606737907131369432387248142638848439) (59618876354276474153473166807994859625283542578125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G005082F00LogH4 = N3.frac (187288152482386309556788) (1684931485879590158926875) := rfl
  have hInt19 : (5054794457638770476780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1684931485879590158926875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8516982336325210593353309543999265660754791796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2426917026917632642129 : Int) * (187288152482386309556788 : Int) * (8516982336325210593353309543999265660754791796875 : Int) = (454532806199449221974546490445941055406721652 : Int) * 5054794457638770476780625 * 1684931485879590158926875 := rfl
  have hBridge23 : ((q11EdgeS003G005082F00LogY ^ 2) * q11EdgeS003G005082F00LogH4) = N3.frac (454532806199449221974546490445941055406721652) (8516982336325210593353309543999265660754791796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8516982336325210593353309543999265660754791796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (59618876354276474153473166807994859625283542578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8516982336325210593353309543999265660754791796875 + (454532806199449221974546490445941055406721652 : Int) * 7) * (59618876354276474153473166807994859625283542578125 : Int) = (8520164065968606737907131369432387248142638848439 : Int) * 7 * 8516982336325210593353309543999265660754791796875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G005082F00LogY ^ 2) * q11EdgeS003G005082F00LogH4)) = N3.frac (8520164065968606737907131369432387248142638848439) (59618876354276474153473166807994859625283542578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (59618876354276474153473166807994859625283542578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (59618876354276474153473166807994859625283542578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8520164065968606737907131369432387248142638848439 : Int) * 59618876354276474153473166807994859625283542578125 = (8520164065968606737907131369432387248142638848439 : Int) * 59618876354276474153473166807994859625283542578125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G005082F00LogY ^ 2) * q11EdgeS003G005082F00LogH4)) = q11EdgeS003G005082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G005082F00LogY ^ 2) 3 2 q11EdgeS003G005082F00LogH4 q11EdgeS003G005082F00LogH3 q11EdgeS003G005082F00LogH4_exact hBridge32
theorem q11EdgeS003G005082F00LogH2_exact : hsum (q11EdgeS003G005082F00LogY ^ 2) 2 4 = q11EdgeS003G005082F00LogH2 := by
  have hBridge1 : q11EdgeS003G005082F00LogY = N3.frac (49263749623) (2248287005175) := rfl
  have hInt2 : (2248287005175 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2248287005175 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5054794457638770476780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49263749623 : Int) * (49263749623 : Int) * (5054794457638770476780625 : Int) = (2426917026917632642129 : Int) * 2248287005175 * 2248287005175 := rfl
  have hBridge6 : (q11EdgeS003G005082F00LogY * q11EdgeS003G005082F00LogY) = N3.frac (2426917026917632642129) (5054794457638770476780625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082F00LogY ^ 2) = (q11EdgeS003G005082F00LogY * q11EdgeS003G005082F00LogY) := pow_two q11EdgeS003G005082F00LogY
  have hBridge8 : (q11EdgeS003G005082F00LogY ^ 2) = N3.frac (2426917026917632642129) (5054794457638770476780625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082F00LogH2 = N3.frac (60292910884493404553622201325574093663267029197618638034998197090067052256) (301361165766247867870426244263961624169601616005116276875707138862548828125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G005082F00LogH3 = N3.frac (8520164065968606737907131369432387248142638848439) (59618876354276474153473166807994859625283542578125) := rfl
  have hInt19 : (5054794457638770476780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (59618876354276474153473166807994859625283542578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (301361165766247867870426244263961624169601616005116276875707138862548828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2426917026917632642129 : Int) * (8520164065968606737907131369432387248142638848439 : Int) * (301361165766247867870426244263961624169601616005116276875707138862548828125 : Int) = (20677731243830979536952472781768829346705996595382659856769317557286631 : Int) * 5054794457638770476780625 * 59618876354276474153473166807994859625283542578125 := rfl
  have hBridge23 : ((q11EdgeS003G005082F00LogY ^ 2) * q11EdgeS003G005082F00LogH3) = N3.frac (20677731243830979536952472781768829346705996595382659856769317557286631) (301361165766247867870426244263961624169601616005116276875707138862548828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (301361165766247867870426244263961624169601616005116276875707138862548828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (301361165766247867870426244263961624169601616005116276875707138862548828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 301361165766247867870426244263961624169601616005116276875707138862548828125 + (20677731243830979536952472781768829346705996595382659856769317557286631 : Int) * 5) * (301361165766247867870426244263961624169601616005116276875707138862548828125 : Int) = (60292910884493404553622201325574093663267029197618638034998197090067052256 : Int) * 5 * 301361165766247867870426244263961624169601616005116276875707138862548828125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G005082F00LogY ^ 2) * q11EdgeS003G005082F00LogH3)) = N3.frac (60292910884493404553622201325574093663267029197618638034998197090067052256) (301361165766247867870426244263961624169601616005116276875707138862548828125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (301361165766247867870426244263961624169601616005116276875707138862548828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (301361165766247867870426244263961624169601616005116276875707138862548828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (60292910884493404553622201325574093663267029197618638034998197090067052256 : Int) * 301361165766247867870426244263961624169601616005116276875707138862548828125 = (60292910884493404553622201325574093663267029197618638034998197090067052256 : Int) * 301361165766247867870426244263961624169601616005116276875707138862548828125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G005082F00LogY ^ 2) * q11EdgeS003G005082F00LogH3)) = q11EdgeS003G005082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G005082F00LogY ^ 2) 2 3 q11EdgeS003G005082F00LogH3 q11EdgeS003G005082F00LogH2 q11EdgeS003G005082F00LogH3_exact hBridge32
theorem q11EdgeS003G005082F00LogH1_exact : hsum (q11EdgeS003G005082F00LogY ^ 2) 1 5 = q11EdgeS003G005082F00LogH1 := by
  have hBridge1 : q11EdgeS003G005082F00LogY = N3.frac (49263749623) (2248287005175) := rfl
  have hInt2 : (2248287005175 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2248287005175 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5054794457638770476780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49263749623 : Int) * (49263749623 : Int) * (5054794457638770476780625 : Int) = (2426917026917632642129 : Int) * 2248287005175 * 2248287005175 := rfl
  have hBridge6 : (q11EdgeS003G005082F00LogY * q11EdgeS003G005082F00LogY) = N3.frac (2426917026917632642129) (5054794457638770476780625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082F00LogY ^ 2) = (q11EdgeS003G005082F00LogY * q11EdgeS003G005082F00LogY) := pow_two q11EdgeS003G005082F00LogY
  have hBridge8 : (q11EdgeS003G005082F00LogY ^ 2) = N3.frac (2426917026917632642129) (5054794457638770476780625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082F00LogH1 = N3.frac (507919242712957503085735840693076778004580227760986388646790174215084922893643561790607982808452399) (1523318750462788495739170089052655782940953999726008811845154327586978236862023001914225616455078125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G005082F00LogH2 = N3.frac (60292910884493404553622201325574093663267029197618638034998197090067052256) (301361165766247867870426244263961624169601616005116276875707138862548828125) := rfl
  have hInt19 : (5054794457638770476780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (301361165766247867870426244263961624169601616005116276875707138862548828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1523318750462788495739170089052655782940953999726008811845154327586978236862023001914225616455078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2426917026917632642129 : Int) * (60292910884493404553622201325574093663267029197618638034998197090067052256 : Int) * (1523318750462788495739170089052655782940953999726008811845154327586978236862023001914225616455078125 : Int) = (146325892028004506012477675524850357595561185650118031738731686092177272969227819199443990093024 : Int) * 5054794457638770476780625 * 301361165766247867870426244263961624169601616005116276875707138862548828125 := rfl
  have hBridge23 : ((q11EdgeS003G005082F00LogY ^ 2) * q11EdgeS003G005082F00LogH2) = N3.frac (146325892028004506012477675524850357595561185650118031738731686092177272969227819199443990093024) (1523318750462788495739170089052655782940953999726008811845154327586978236862023001914225616455078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1523318750462788495739170089052655782940953999726008811845154327586978236862023001914225616455078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1523318750462788495739170089052655782940953999726008811845154327586978236862023001914225616455078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1523318750462788495739170089052655782940953999726008811845154327586978236862023001914225616455078125 + (146325892028004506012477675524850357595561185650118031738731686092177272969227819199443990093024 : Int) * 3) * (1523318750462788495739170089052655782940953999726008811845154327586978236862023001914225616455078125 : Int) = (507919242712957503085735840693076778004580227760986388646790174215084922893643561790607982808452399 : Int) * 3 * 1523318750462788495739170089052655782940953999726008811845154327586978236862023001914225616455078125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G005082F00LogY ^ 2) * q11EdgeS003G005082F00LogH2)) = N3.frac (507919242712957503085735840693076778004580227760986388646790174215084922893643561790607982808452399) (1523318750462788495739170089052655782940953999726008811845154327586978236862023001914225616455078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1523318750462788495739170089052655782940953999726008811845154327586978236862023001914225616455078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1523318750462788495739170089052655782940953999726008811845154327586978236862023001914225616455078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (507919242712957503085735840693076778004580227760986388646790174215084922893643561790607982808452399 : Int) * 1523318750462788495739170089052655782940953999726008811845154327586978236862023001914225616455078125 = (507919242712957503085735840693076778004580227760986388646790174215084922893643561790607982808452399 : Int) * 1523318750462788495739170089052655782940953999726008811845154327586978236862023001914225616455078125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G005082F00LogY ^ 2) * q11EdgeS003G005082F00LogH2)) = q11EdgeS003G005082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G005082F00LogY ^ 2) 1 4 q11EdgeS003G005082F00LogH2 q11EdgeS003G005082F00LogH1 q11EdgeS003G005082F00LogH2_exact hBridge32
theorem q11EdgeS003G005082F00LogH0_exact : hsum (q11EdgeS003G005082F00LogY ^ 2) 0 6 = q11EdgeS003G005082F00LogH0 := by
  have hBridge1 : q11EdgeS003G005082F00LogY = N3.frac (49263749623) (2248287005175) := rfl
  have hInt2 : (2248287005175 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2248287005175 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5054794457638770476780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49263749623 : Int) * (49263749623 : Int) * (5054794457638770476780625 : Int) = (2426917026917632642129 : Int) * 2248287005175 * 2248287005175 := rfl
  have hBridge6 : (q11EdgeS003G005082F00LogY * q11EdgeS003G005082F00LogY) = N3.frac (2426917026917632642129) (5054794457638770476780625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082F00LogY ^ 2) = (q11EdgeS003G005082F00LogY * q11EdgeS003G005082F00LogY) := pow_two q11EdgeS003G005082F00LogY
  have hBridge8 : (q11EdgeS003G005082F00LogY ^ 2) = N3.frac (2426917026917632642129) (5054794457638770476780625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082F00LogH0 = N3.frac (7701295854914959703819438483087225461977218287546178840777435786462632329844531105950916016852687244113014627927290759845596) (7700063177056520517547706411214208751854446410407084147705410771754859073942604560617108100910652409815649183368682861328125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G005082F00LogH1 = N3.frac (507919242712957503085735840693076778004580227760986388646790174215084922893643561790607982808452399) (1523318750462788495739170089052655782940953999726008811845154327586978236862023001914225616455078125) := rfl
  have hInt19 : (5054794457638770476780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1523318750462788495739170089052655782940953999726008811845154327586978236862023001914225616455078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7700063177056520517547706411214208751854446410407084147705410771754859073942604560617108100910652409815649183368682861328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2426917026917632642129 : Int) * (507919242712957503085735840693076778004580227760986388646790174215084922893643561790607982808452399 : Int) * (7700063177056520517547706411214208751854446410407084147705410771754859073942604560617108100910652409815649183368682861328125 : Int) = (1232677858439186271732071873016710122771877139094693072025014707773255901926545333807915942034834297365444558607898517471 : Int) * 5054794457638770476780625 * 1523318750462788495739170089052655782940953999726008811845154327586978236862023001914225616455078125 := rfl
  have hBridge23 : ((q11EdgeS003G005082F00LogY ^ 2) * q11EdgeS003G005082F00LogH1) = N3.frac (1232677858439186271732071873016710122771877139094693072025014707773255901926545333807915942034834297365444558607898517471) (7700063177056520517547706411214208751854446410407084147705410771754859073942604560617108100910652409815649183368682861328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7700063177056520517547706411214208751854446410407084147705410771754859073942604560617108100910652409815649183368682861328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7700063177056520517547706411214208751854446410407084147705410771754859073942604560617108100910652409815649183368682861328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7700063177056520517547706411214208751854446410407084147705410771754859073942604560617108100910652409815649183368682861328125 + (1232677858439186271732071873016710122771877139094693072025014707773255901926545333807915942034834297365444558607898517471 : Int) * 1) * (7700063177056520517547706411214208751854446410407084147705410771754859073942604560617108100910652409815649183368682861328125 : Int) = (7701295854914959703819438483087225461977218287546178840777435786462632329844531105950916016852687244113014627927290759845596 : Int) * 1 * 7700063177056520517547706411214208751854446410407084147705410771754859073942604560617108100910652409815649183368682861328125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G005082F00LogY ^ 2) * q11EdgeS003G005082F00LogH1)) = N3.frac (7701295854914959703819438483087225461977218287546178840777435786462632329844531105950916016852687244113014627927290759845596) (7700063177056520517547706411214208751854446410407084147705410771754859073942604560617108100910652409815649183368682861328125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7700063177056520517547706411214208751854446410407084147705410771754859073942604560617108100910652409815649183368682861328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7700063177056520517547706411214208751854446410407084147705410771754859073942604560617108100910652409815649183368682861328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7701295854914959703819438483087225461977218287546178840777435786462632329844531105950916016852687244113014627927290759845596 : Int) * 7700063177056520517547706411214208751854446410407084147705410771754859073942604560617108100910652409815649183368682861328125 = (7701295854914959703819438483087225461977218287546178840777435786462632329844531105950916016852687244113014627927290759845596 : Int) * 7700063177056520517547706411214208751854446410407084147705410771754859073942604560617108100910652409815649183368682861328125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G005082F00LogY ^ 2) * q11EdgeS003G005082F00LogH1)) = q11EdgeS003G005082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G005082F00LogY ^ 2) 0 5 q11EdgeS003G005082F00LogH1 q11EdgeS003G005082F00LogH0 q11EdgeS003G005082F00LogH1_exact hBridge32
theorem q11EdgeS003G005082F00LogP0_exact : (q11EdgeS003G005082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G005082F00LogP0 := by
  have hBridge1 : q11EdgeS003G005082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G005082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G005082F00LogP1_exact : (q11EdgeS003G005082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G005082F00LogP1 := by
  have hBridge1 : q11EdgeS003G005082F00LogP1 = N3.frac (2426917026917632642129) (5054794457638770476780625) := rfl
  have hBridge2 : q11EdgeS003G005082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G005082F00LogY = N3.frac (49263749623) (2248287005175) := rfl
  have hInt4 : (2248287005175 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2248287005175 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5054794457638770476780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49263749623 : Int) * (49263749623 : Int) * (5054794457638770476780625 : Int) = (2426917026917632642129 : Int) * 2248287005175 * 2248287005175 := rfl
  have hBridge8 : (q11EdgeS003G005082F00LogY * q11EdgeS003G005082F00LogY) = N3.frac (2426917026917632642129) (5054794457638770476780625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082F00LogY ^ 2) = (q11EdgeS003G005082F00LogY * q11EdgeS003G005082F00LogY) := pow_two q11EdgeS003G005082F00LogY
  have hBridge10 : (q11EdgeS003G005082F00LogY ^ 2) = N3.frac (2426917026917632642129) (5054794457638770476780625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5054794457638770476780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5054794457638770476780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2426917026917632642129 : Int) * (5054794457638770476780625 : Int) = (2426917026917632642129 : Int) * 1 * 5054794457638770476780625 := rfl
  have hBridge15 : (q11EdgeS003G005082F00LogP0 * (q11EdgeS003G005082F00LogY ^ 2)) = N3.frac (2426917026917632642129) (5054794457638770476780625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5054794457638770476780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5054794457638770476780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2426917026917632642129 : Int) * 5054794457638770476780625 = (2426917026917632642129 : Int) * 5054794457638770476780625 := rfl
  have hBridge19 : (q11EdgeS003G005082F00LogP0 * (q11EdgeS003G005082F00LogY ^ 2)) = q11EdgeS003G005082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082F00LogY ^ 2) 0 q11EdgeS003G005082F00LogP0 q11EdgeS003G005082F00LogP1 q11EdgeS003G005082F00LogP0_exact hBridge19
theorem q11EdgeS003G005082F00LogP2_exact : (q11EdgeS003G005082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G005082F00LogP2 := by
  have hBridge1 : q11EdgeS003G005082F00LogP2 = N3.frac (5889926255542721242434519642608649385652641) (25550947008975631780059928631997796982264375390625) := rfl
  have hBridge2 : q11EdgeS003G005082F00LogP1 = N3.frac (2426917026917632642129) (5054794457638770476780625) := rfl
  have hBridge3 : q11EdgeS003G005082F00LogY = N3.frac (49263749623) (2248287005175) := rfl
  have hInt4 : (2248287005175 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2248287005175 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5054794457638770476780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49263749623 : Int) * (49263749623 : Int) * (5054794457638770476780625 : Int) = (2426917026917632642129 : Int) * 2248287005175 * 2248287005175 := rfl
  have hBridge8 : (q11EdgeS003G005082F00LogY * q11EdgeS003G005082F00LogY) = N3.frac (2426917026917632642129) (5054794457638770476780625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082F00LogY ^ 2) = (q11EdgeS003G005082F00LogY * q11EdgeS003G005082F00LogY) := pow_two q11EdgeS003G005082F00LogY
  have hBridge10 : (q11EdgeS003G005082F00LogY ^ 2) = N3.frac (2426917026917632642129) (5054794457638770476780625) := hBridge9.trans hBridge8
  have hInt11 : (5054794457638770476780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5054794457638770476780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (25550947008975631780059928631997796982264375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2426917026917632642129 : Int) * (2426917026917632642129 : Int) * (25550947008975631780059928631997796982264375390625 : Int) = (5889926255542721242434519642608649385652641 : Int) * 5054794457638770476780625 * 5054794457638770476780625 := rfl
  have hBridge15 : (q11EdgeS003G005082F00LogP1 * (q11EdgeS003G005082F00LogY ^ 2)) = N3.frac (5889926255542721242434519642608649385652641) (25550947008975631780059928631997796982264375390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (25550947008975631780059928631997796982264375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (25550947008975631780059928631997796982264375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5889926255542721242434519642608649385652641 : Int) * 25550947008975631780059928631997796982264375390625 = (5889926255542721242434519642608649385652641 : Int) * 25550947008975631780059928631997796982264375390625 := rfl
  have hBridge19 : (q11EdgeS003G005082F00LogP1 * (q11EdgeS003G005082F00LogY ^ 2)) = q11EdgeS003G005082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082F00LogY ^ 2) 1 q11EdgeS003G005082F00LogP1 q11EdgeS003G005082F00LogP2 q11EdgeS003G005082F00LogP1_exact hBridge19
theorem q11EdgeS003G005082F00LogP3_exact : (q11EdgeS003G005082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G005082F00LogP3 := by
  have hBridge1 : q11EdgeS003G005082F00LogP3 = N3.frac (14294362316865845645454844335308088060826758306470291625856712689) (129154785328391943373039818970269267501257835430764118661017345226806640625) := rfl
  have hBridge2 : q11EdgeS003G005082F00LogP2 = N3.frac (5889926255542721242434519642608649385652641) (25550947008975631780059928631997796982264375390625) := rfl
  have hBridge3 : q11EdgeS003G005082F00LogY = N3.frac (49263749623) (2248287005175) := rfl
  have hInt4 : (2248287005175 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2248287005175 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5054794457638770476780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49263749623 : Int) * (49263749623 : Int) * (5054794457638770476780625 : Int) = (2426917026917632642129 : Int) * 2248287005175 * 2248287005175 := rfl
  have hBridge8 : (q11EdgeS003G005082F00LogY * q11EdgeS003G005082F00LogY) = N3.frac (2426917026917632642129) (5054794457638770476780625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082F00LogY ^ 2) = (q11EdgeS003G005082F00LogY * q11EdgeS003G005082F00LogY) := pow_two q11EdgeS003G005082F00LogY
  have hBridge10 : (q11EdgeS003G005082F00LogY ^ 2) = N3.frac (2426917026917632642129) (5054794457638770476780625) := hBridge9.trans hBridge8
  have hInt11 : (25550947008975631780059928631997796982264375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5054794457638770476780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (129154785328391943373039818970269267501257835430764118661017345226806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5889926255542721242434519642608649385652641 : Int) * (2426917026917632642129 : Int) * (129154785328391943373039818970269267501257835430764118661017345226806640625 : Int) = (14294362316865845645454844335308088060826758306470291625856712689 : Int) * 25550947008975631780059928631997796982264375390625 * 5054794457638770476780625 := rfl
  have hBridge15 : (q11EdgeS003G005082F00LogP2 * (q11EdgeS003G005082F00LogY ^ 2)) = N3.frac (14294362316865845645454844335308088060826758306470291625856712689) (129154785328391943373039818970269267501257835430764118661017345226806640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (129154785328391943373039818970269267501257835430764118661017345226806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (129154785328391943373039818970269267501257835430764118661017345226806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14294362316865845645454844335308088060826758306470291625856712689 : Int) * 129154785328391943373039818970269267501257835430764118661017345226806640625 = (14294362316865845645454844335308088060826758306470291625856712689 : Int) * 129154785328391943373039818970269267501257835430764118661017345226806640625 := rfl
  have hBridge19 : (q11EdgeS003G005082F00LogP2 * (q11EdgeS003G005082F00LogY ^ 2)) = q11EdgeS003G005082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082F00LogY ^ 2) 2 q11EdgeS003G005082F00LogP2 q11EdgeS003G005082F00LogP3 q11EdgeS003G005082F00LogP2_exact hBridge19
theorem q11EdgeS003G005082F00LogP4_exact : (q11EdgeS003G005082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G005082F00LogP4 := by
  have hBridge1 : q11EdgeS003G005082F00LogP4 = N3.frac (34691231295731501215217141069617470057698953020839534998885309082004381311977510274881) (652850893055480783888215752451138192688980285596860919362208997537276387226581286534668121337890625) := rfl
  have hBridge2 : q11EdgeS003G005082F00LogP3 = N3.frac (14294362316865845645454844335308088060826758306470291625856712689) (129154785328391943373039818970269267501257835430764118661017345226806640625) := rfl
  have hBridge3 : q11EdgeS003G005082F00LogY = N3.frac (49263749623) (2248287005175) := rfl
  have hInt4 : (2248287005175 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2248287005175 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5054794457638770476780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49263749623 : Int) * (49263749623 : Int) * (5054794457638770476780625 : Int) = (2426917026917632642129 : Int) * 2248287005175 * 2248287005175 := rfl
  have hBridge8 : (q11EdgeS003G005082F00LogY * q11EdgeS003G005082F00LogY) = N3.frac (2426917026917632642129) (5054794457638770476780625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082F00LogY ^ 2) = (q11EdgeS003G005082F00LogY * q11EdgeS003G005082F00LogY) := pow_two q11EdgeS003G005082F00LogY
  have hBridge10 : (q11EdgeS003G005082F00LogY ^ 2) = N3.frac (2426917026917632642129) (5054794457638770476780625) := hBridge9.trans hBridge8
  have hInt11 : (129154785328391943373039818970269267501257835430764118661017345226806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5054794457638770476780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (652850893055480783888215752451138192688980285596860919362208997537276387226581286534668121337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14294362316865845645454844335308088060826758306470291625856712689 : Int) * (2426917026917632642129 : Int) * (652850893055480783888215752451138192688980285596860919362208997537276387226581286534668121337890625 : Int) = (34691231295731501215217141069617470057698953020839534998885309082004381311977510274881 : Int) * 129154785328391943373039818970269267501257835430764118661017345226806640625 * 5054794457638770476780625 := rfl
  have hBridge15 : (q11EdgeS003G005082F00LogP3 * (q11EdgeS003G005082F00LogY ^ 2)) = N3.frac (34691231295731501215217141069617470057698953020839534998885309082004381311977510274881) (652850893055480783888215752451138192688980285596860919362208997537276387226581286534668121337890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (652850893055480783888215752451138192688980285596860919362208997537276387226581286534668121337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (652850893055480783888215752451138192688980285596860919362208997537276387226581286534668121337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34691231295731501215217141069617470057698953020839534998885309082004381311977510274881 : Int) * 652850893055480783888215752451138192688980285596860919362208997537276387226581286534668121337890625 = (34691231295731501215217141069617470057698953020839534998885309082004381311977510274881 : Int) * 652850893055480783888215752451138192688980285596860919362208997537276387226581286534668121337890625 := rfl
  have hBridge19 : (q11EdgeS003G005082F00LogP3 * (q11EdgeS003G005082F00LogY ^ 2)) = q11EdgeS003G005082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082F00LogY ^ 2) 3 q11EdgeS003G005082F00LogP3 q11EdgeS003G005082F00LogP4 q11EdgeS003G005082F00LogP3_exact hBridge19
theorem q11EdgeS003G005082F00LogP5_exact : (q11EdgeS003G005082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G005082F00LogP5 := by
  have hBridge1 : q11EdgeS003G005082F00LogP5 = N3.frac (84192739916348627656360519568793768810237587645032436641307676131155756455396917365662553211272297091061649) (3300027075881365936091874176234660893651905604460178920445176045037796745975401954550189186104565318492421078586578369140625) := rfl
  have hBridge2 : q11EdgeS003G005082F00LogP4 = N3.frac (34691231295731501215217141069617470057698953020839534998885309082004381311977510274881) (652850893055480783888215752451138192688980285596860919362208997537276387226581286534668121337890625) := rfl
  have hBridge3 : q11EdgeS003G005082F00LogY = N3.frac (49263749623) (2248287005175) := rfl
  have hInt4 : (2248287005175 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2248287005175 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5054794457638770476780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49263749623 : Int) * (49263749623 : Int) * (5054794457638770476780625 : Int) = (2426917026917632642129 : Int) * 2248287005175 * 2248287005175 := rfl
  have hBridge8 : (q11EdgeS003G005082F00LogY * q11EdgeS003G005082F00LogY) = N3.frac (2426917026917632642129) (5054794457638770476780625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082F00LogY ^ 2) = (q11EdgeS003G005082F00LogY * q11EdgeS003G005082F00LogY) := pow_two q11EdgeS003G005082F00LogY
  have hBridge10 : (q11EdgeS003G005082F00LogY ^ 2) = N3.frac (2426917026917632642129) (5054794457638770476780625) := hBridge9.trans hBridge8
  have hInt11 : (652850893055480783888215752451138192688980285596860919362208997537276387226581286534668121337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5054794457638770476780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3300027075881365936091874176234660893651905604460178920445176045037796745975401954550189186104565318492421078586578369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34691231295731501215217141069617470057698953020839534998885309082004381311977510274881 : Int) * (2426917026917632642129 : Int) * (3300027075881365936091874176234660893651905604460178920445176045037796745975401954550189186104565318492421078586578369140625 : Int) = (84192739916348627656360519568793768810237587645032436641307676131155756455396917365662553211272297091061649 : Int) * 652850893055480783888215752451138192688980285596860919362208997537276387226581286534668121337890625 * 5054794457638770476780625 := rfl
  have hBridge15 : (q11EdgeS003G005082F00LogP4 * (q11EdgeS003G005082F00LogY ^ 2)) = N3.frac (84192739916348627656360519568793768810237587645032436641307676131155756455396917365662553211272297091061649) (3300027075881365936091874176234660893651905604460178920445176045037796745975401954550189186104565318492421078586578369140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3300027075881365936091874176234660893651905604460178920445176045037796745975401954550189186104565318492421078586578369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3300027075881365936091874176234660893651905604460178920445176045037796745975401954550189186104565318492421078586578369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (84192739916348627656360519568793768810237587645032436641307676131155756455396917365662553211272297091061649 : Int) * 3300027075881365936091874176234660893651905604460178920445176045037796745975401954550189186104565318492421078586578369140625 = (84192739916348627656360519568793768810237587645032436641307676131155756455396917365662553211272297091061649 : Int) * 3300027075881365936091874176234660893651905604460178920445176045037796745975401954550189186104565318492421078586578369140625 := rfl
  have hBridge19 : (q11EdgeS003G005082F00LogP4 * (q11EdgeS003G005082F00LogY ^ 2)) = q11EdgeS003G005082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082F00LogY ^ 2) 4 q11EdgeS003G005082F00LogP4 q11EdgeS003G005082F00LogP5 q11EdgeS003G005082F00LogP4_exact hBridge19
theorem q11EdgeS003G005082F00LogP6_exact : (q11EdgeS003G005082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G005082F00LogP6 := by
  have hBridge1 : q11EdgeS003G005082F00LogP6 = N3.frac (204328794045834306588474535774301120452348798411746375181994175924265667909353673873235039182722524056323639899069815881493610721) (16680958573223006791995533703409888347653560442472342165669634869385895751014205273782850901849101057378736872218769451437459380054533481597900390625) := rfl
  have hBridge2 : q11EdgeS003G005082F00LogP5 = N3.frac (84192739916348627656360519568793768810237587645032436641307676131155756455396917365662553211272297091061649) (3300027075881365936091874176234660893651905604460178920445176045037796745975401954550189186104565318492421078586578369140625) := rfl
  have hBridge3 : q11EdgeS003G005082F00LogY = N3.frac (49263749623) (2248287005175) := rfl
  have hInt4 : (2248287005175 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2248287005175 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5054794457638770476780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49263749623 : Int) * (49263749623 : Int) * (5054794457638770476780625 : Int) = (2426917026917632642129 : Int) * 2248287005175 * 2248287005175 := rfl
  have hBridge8 : (q11EdgeS003G005082F00LogY * q11EdgeS003G005082F00LogY) = N3.frac (2426917026917632642129) (5054794457638770476780625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082F00LogY ^ 2) = (q11EdgeS003G005082F00LogY * q11EdgeS003G005082F00LogY) := pow_two q11EdgeS003G005082F00LogY
  have hBridge10 : (q11EdgeS003G005082F00LogY ^ 2) = N3.frac (2426917026917632642129) (5054794457638770476780625) := hBridge9.trans hBridge8
  have hInt11 : (3300027075881365936091874176234660893651905604460178920445176045037796745975401954550189186104565318492421078586578369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5054794457638770476780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16680958573223006791995533703409888347653560442472342165669634869385895751014205273782850901849101057378736872218769451437459380054533481597900390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (84192739916348627656360519568793768810237587645032436641307676131155756455396917365662553211272297091061649 : Int) * (2426917026917632642129 : Int) * (16680958573223006791995533703409888347653560442472342165669634869385895751014205273782850901849101057378736872218769451437459380054533481597900390625 : Int) = (204328794045834306588474535774301120452348798411746375181994175924265667909353673873235039182722524056323639899069815881493610721 : Int) * 3300027075881365936091874176234660893651905604460178920445176045037796745975401954550189186104565318492421078586578369140625 * 5054794457638770476780625 := rfl
  have hBridge15 : (q11EdgeS003G005082F00LogP5 * (q11EdgeS003G005082F00LogY ^ 2)) = N3.frac (204328794045834306588474535774301120452348798411746375181994175924265667909353673873235039182722524056323639899069815881493610721) (16680958573223006791995533703409888347653560442472342165669634869385895751014205273782850901849101057378736872218769451437459380054533481597900390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (16680958573223006791995533703409888347653560442472342165669634869385895751014205273782850901849101057378736872218769451437459380054533481597900390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (16680958573223006791995533703409888347653560442472342165669634869385895751014205273782850901849101057378736872218769451437459380054533481597900390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (204328794045834306588474535774301120452348798411746375181994175924265667909353673873235039182722524056323639899069815881493610721 : Int) * 16680958573223006791995533703409888347653560442472342165669634869385895751014205273782850901849101057378736872218769451437459380054533481597900390625 = (204328794045834306588474535774301120452348798411746375181994175924265667909353673873235039182722524056323639899069815881493610721 : Int) * 16680958573223006791995533703409888347653560442472342165669634869385895751014205273782850901849101057378736872218769451437459380054533481597900390625 := rfl
  have hBridge19 : (q11EdgeS003G005082F00LogP5 * (q11EdgeS003G005082F00LogY ^ 2)) = q11EdgeS003G005082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082F00LogY ^ 2) 5 q11EdgeS003G005082F00LogP5 q11EdgeS003G005082F00LogP6 q11EdgeS003G005082F00LogP5_exact hBridge19
def q11EdgeS003G005082F00LogPositive : QI := ⟨((583640541509 : Rat) / 274877906944), ((1167281083019 : Rat) / 549755813888)⟩
theorem q11EdgeS003G005082F00LogPositive_exact : logPos q11EdgeS003G005082F00LogArgument q11EdgeS003G005082F00LogK = q11EdgeS003G005082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G005082F00LogArgument q11EdgeS003G005082F00LogK q11EdgeS003G005082F00LogDown q11EdgeS003G005082F00LogUp q11EdgeS003G005082F00LogY q11EdgeS003G005082F00LogH0 q11EdgeS003G005082F00LogP6 q11EdgeS003G005082F00LogPositive
    q11EdgeS003G005082F00LogDown_exact q11EdgeS003G005082F00LogUp_exact q11EdgeS003G005082F00LogY_exact q11EdgeS003G005082F00LogH0_exact q11EdgeS003G005082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G005082F00LogDown = N3.frac (1148775377399) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G005082F00LogUp = N3.frac (143596922175) (137438953472) := rfl
  have hBridge6 : q11EdgeS003G005082F00LogY = N3.frac (49263749623) (2248287005175) := rfl
  have hBridge7 : q11EdgeS003G005082F00LogH0 = N3.frac (7701295854914959703819438483087225461977218287546178840777435786462632329844531105950916016852687244113014627927290759845596) (7700063177056520517547706411214208751854446410407084147705410771754859073942604560617108100910652409815649183368682861328125) := rfl
  have hBridge8 : q11EdgeS003G005082F00LogP6 = N3.frac (204328794045834306588474535774301120452348798411746375181994175924265667909353673873235039182722524056323639899069815881493610721) (16680958573223006791995533703409888347653560442472342165669634869385895751014205273782850901849101057378736872218769451437459380054533481597900390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1148775377399 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1148775377398 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G005082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2248287005175 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2248287005174 rfl
  have hInt15 : (0 : Int) * 2248287005175 ≤ (49263749623 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49263749623 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G005082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2248287005175 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7700063177056520517547706411214208751854446410407084147705410771754859073942604560617108100910652409815649183368682861328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (17311951980002700286103273882458940430114108047561672171048815332171917586608592287429134722065642396719822676324410408179759979248046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (49263749623 : Int) * (7701295854914959703819438483087225461977218287546178840777435786462632329844531105950916016852687244113014627927290759845596 : Int) * (17311951980002700286103273882458940430114108047561672171048815332171917586608592287429134722065642396719822676324410408179759979248046875 : Int) = (379394710769178308806095054231259995228596188247691773462439979252255211942966130919401211981731232868709433345946555441754863483210308 : Int) * 2248287005175 * 7700063177056520517547706411214208751854446410407084147705410771754859073942604560617108100910652409815649183368682861328125 := rfl
  have hBridge21 : (q11EdgeS003G005082F00LogY * q11EdgeS003G005082F00LogH0) = N3.frac (379394710769178308806095054231259995228596188247691773462439979252255211942966130919401211981731232868709433345946555441754863483210308) (17311951980002700286103273882458940430114108047561672171048815332171917586608592287429134722065642396719822676324410408179759979248046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (17311951980002700286103273882458940430114108047561672171048815332171917586608592287429134722065642396719822676324410408179759979248046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (17311951980002700286103273882458940430114108047561672171048815332171917586608592287429134722065642396719822676324410408179759979248046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (379394710769178308806095054231259995228596188247691773462439979252255211942966130919401211981731232868709433345946555441754863483210308 : Int) * (17311951980002700286103273882458940430114108047561672171048815332171917586608592287429134722065642396719822676324410408179759979248046875 : Int) = (758789421538356617612190108462519990457192376495383546924879958504510423885932261838802423963462465737418866691893110883509726966420616 : Int) * 1 * 17311951980002700286103273882458940430114108047561672171048815332171917586608592287429134722065642396719822676324410408179759979248046875 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G005082F00LogY * q11EdgeS003G005082F00LogH0)) = N3.frac (758789421538356617612190108462519990457192376495383546924879958504510423885932261838802423963462465737418866691893110883509726966420616) (17311951980002700286103273882458940430114108047561672171048815332171917586608592287429134722065642396719822676324410408179759979248046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2248287005175 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (16680958573223006791995533703409888347653560442472342165669634869385895751014205273782850901849101057378736872218769451437459380054533481597900390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (37503582394039794887784322632015194558627152645631990040421257078927367849432485043875936797391863286059966158165083827396103148393519209523509442806243896484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (49263749623 : Int) * (204328794045834306588474535774301120452348798411746375181994175924265667909353673873235039182722524056323639899069815881493610721 : Int) * (37503582394039794887784322632015194558627152645631990040421257078927367849432485043875936797391863286059966158165083827396103148393519209523509442806243896484375 : Int) = (10066002550643514465918428827896326835772875707221173489143582140577238474021265249446247611328236972593322145843788400182610277833572508183 : Int) * 2248287005175 * 16680958573223006791995533703409888347653560442472342165669634869385895751014205273782850901849101057378736872218769451437459380054533481597900390625 := rfl
  have hBridge31 : (q11EdgeS003G005082F00LogY * q11EdgeS003G005082F00LogP6) = N3.frac (10066002550643514465918428827896326835772875707221173489143582140577238474021265249446247611328236972593322145843788400182610277833572508183) (37503582394039794887784322632015194558627152645631990040421257078927367849432485043875936797391863286059966158165083827396103148393519209523509442806243896484375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2248287005175 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2248287005175 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5054794457638770476780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (49263749623 : Int) * (49263749623 : Int) * (5054794457638770476780625 : Int) = (2426917026917632642129 : Int) * 2248287005175 * 2248287005175 := rfl
  have hBridge36 : (q11EdgeS003G005082F00LogY * q11EdgeS003G005082F00LogY) = N3.frac (2426917026917632642129) (5054794457638770476780625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G005082F00LogY ^ 2) = (q11EdgeS003G005082F00LogY * q11EdgeS003G005082F00LogY) := pow_two q11EdgeS003G005082F00LogY
  have hBridge38 : (q11EdgeS003G005082F00LogY ^ 2) = N3.frac (2426917026917632642129) (5054794457638770476780625) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5054794457638770476780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5054794457638770476780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5054794457638770476780625 - (2426917026917632642129 : Int) * 1) * (5054794457638770476780625 : Int) = (5052367540611852844138496 : Int) * 1 * 5054794457638770476780625 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G005082F00LogY ^ 2)) = N3.frac (5052367540611852844138496) (5054794457638770476780625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (37503582394039794887784322632015194558627152645631990040421257078927367849432485043875936797391863286059966158165083827396103148393519209523509442806243896484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5054794457638770476780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (37485576106455745326175977193122720768608460613101558125297718099054294680124925525133946738868413651441356940859105988994197288739479224320000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5052367540611852844138496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (10066002550643514465918428827896326835772875707221173489143582140577238474021265249446247611328236972593322145843788400182610277833572508183 : Int) * 5054794457638770476780625 * (37485576106455745326175977193122720768608460613101558125297718099054294680124925525133946738868413651441356940859105988994197288739479224320000000000000000000000 : Int) = (10066002550643514465918428827896326835772875707221173489143582140577238474021265249446247611328236972593322145843788400182610277833572508183 : Int) * 37503582394039794887784322632015194558627152645631990040421257078927367849432485043875936797391863286059966158165083827396103148393519209523509442806243896484375 * (5052367540611852844138496 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G005082F00LogY * q11EdgeS003G005082F00LogP6) / ((1 : Rat) - (q11EdgeS003G005082F00LogY ^ 2))) = N3.frac (10066002550643514465918428827896326835772875707221173489143582140577238474021265249446247611328236972593322145843788400182610277833572508183) (37485576106455745326175977193122720768608460613101558125297718099054294680124925525133946738868413651441356940859105988994197288739479224320000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (37485576106455745326175977193122720768608460613101558125297718099054294680124925525133946738868413651441356940859105988994197288739479224320000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (18742788053227872663087988596561360384304230306550779062648859049527147340062462762566973369434206825720678470429552994497098644369739612160000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (10066002550643514465918428827896326835772875707221173489143582140577238474021265249446247611328236972593322145843788400182610277833572508183 : Int) * (18742788053227872663087988596561360384304230306550779062648859049527147340062462762566973369434206825720678470429552994497098644369739612160000000000000000000000 : Int) = (10066002550643514465918428827896326835772875707221173489143582140577238474021265249446247611328236972593322145843788400182610277833572508183 : Int) * 1 * 37485576106455745326175977193122720768608460613101558125297718099054294680124925525133946738868413651441356940859105988994197288739479224320000000000000000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G005082F00LogY * q11EdgeS003G005082F00LogP6) / ((1 : Rat) - (q11EdgeS003G005082F00LogY ^ 2)))) = N3.frac (10066002550643514465918428827896326835772875707221173489143582140577238474021265249446247611328236972593322145843788400182610277833572508183) (18742788053227872663087988596561360384304230306550779062648859049527147340062462762566973369434206825720678470429552994497098644369739612160000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS003G005082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS003G005082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G005082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G005082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((143596922175 : Int) * 1099511627776 - (1148775377399 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS003G005082F00LogUp - q11EdgeS003G005082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1148775377399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1148775377399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1148775377399 : Int) = (1 : Int) * 1099511627776 * (1148775377399 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G005082F00LogUp - q11EdgeS003G005082F00LogDown) / q11EdgeS003G005082F00LogDown) = N3.frac (1) (1148775377399) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (17311951980002700286103273882458940430114108047561672171048815332171917586608592287429134722065642396719822676324410408179759979248046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (18742788053227872663087988596561360384304230306550779062648859049527147340062462762566973369434206825720678470429552994497098644369739612160000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (131199516372595108641615920175929522690129612145855453438542013346690031380437239337968813586039447780044749293006870961479690510588177285120000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((758789421538356617612190108462519990457192376495383546924879958504510423885932261838802423963462465737418866691893110883509726966420616 : Int) * 18742788053227872663087988596561360384304230306550779062648859049527147340062462762566973369434206825720678470429552994497098644369739612160000000000000000000000 - (10066002550643514465918428827896326835772875707221173489143582140577238474021265249446247611328236972593322145843788400182610277833572508183 : Int) * 17311951980002700286103273882458940430114108047561672171048815332171917586608592287429134722065642396719822676324410408179759979248046875) * (131199516372595108641615920175929522690129612145855453438542013346690031380437239337968813586039447780044749293006870961479690510588177285120000000000000000000000 : Int) = (5750524565310055958087241877549591225885532589260394677267853088314404744452124455168619242137220015891669698294168225747236496177367577743014452373824932893023 : Int) * 17311951980002700286103273882458940430114108047561672171048815332171917586608592287429134722065642396719822676324410408179759979248046875 * 18742788053227872663087988596561360384304230306550779062648859049527147340062462762566973369434206825720678470429552994497098644369739612160000000000000000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G005082F00LogY * q11EdgeS003G005082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G005082F00LogY * q11EdgeS003G005082F00LogP6) / ((1 : Rat) - (q11EdgeS003G005082F00LogY ^ 2))))) = N3.frac (5750524565310055958087241877549591225885532589260394677267853088314404744452124455168619242137220015891669698294168225747236496177367577743014452373824932893023) (131199516372595108641615920175929522690129612145855453438542013346690031380437239337968813586039447780044749293006870961479690510588177285120000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G005082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (131199516372595108641615920175929522690129612145855453438542013346690031380437239337968813586039447780044749293006870961479690510588177285120000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (131199516372595108641615920175929522690129612145855453438542013346690031380437239337968813586039447780044749293006870961479690510588177285120000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((5750524565310055958087241877549591225885532589260394677267853088314404744452124455168619242137220015891669698294168225747236496177367577743014452373824932893023 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 131199516372595108641615920175929522690129612145855453438542013346690031380437239337968813586039447780044749293006870961479690510588177285120000000000000000000000) * (131199516372595108641615920175929522690129612145855453438542013346690031380437239337968813586039447780044749293006870961479690510588177285120000000000000000000000 : Int) = (278572249158788103840116935719472619777465685044370007047443652306059810271136343239788178303008706487571260253353199911404617874736446030644053270909533222818143 : Int) * 131199516372595108641615920175929522690129612145855453438542013346690031380437239337968813586039447780044749293006870961479690510588177285120000000000000000000000 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G005082F00LogY * q11EdgeS003G005082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G005082F00LogY * q11EdgeS003G005082F00LogP6) / ((1 : Rat) - (q11EdgeS003G005082F00LogY ^ 2))))) + ((q11EdgeS003G005082F00LogK : Rat) * L2.lo)) = N3.frac (278572249158788103840116935719472619777465685044370007047443652306059810271136343239788178303008706487571260253353199911404617874736446030644053270909533222818143) (131199516372595108641615920175929522690129612145855453438542013346690031380437239337968813586039447780044749293006870961479690510588177285120000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (17311951980002700286103273882458940430114108047561672171048815332171917586608592287429134722065642396719822676324410408179759979248046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (18742788053227872663087988596561360384304230306550779062648859049527147340062462762566973369434206825720678470429552994497098644369739612160000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (26239903274519021728323184035185904538025922429171090687708402669338006276087447867593762717207889556008949858601374192295938102117635457024000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((758789421538356617612190108462519990457192376495383546924879958504510423885932261838802423963462465737418866691893110883509726966420616 : Int) * 18742788053227872663087988596561360384304230306550779062648859049527147340062462762566973369434206825720678470429552994497098644369739612160000000000000000000000 + (10066002550643514465918428827896326835772875707221173489143582140577238474021265249446247611328236972593322145843788400182610277833572508183 : Int) * 17311951980002700286103273882458940430114108047561672171048815332171917586608592287429134722065642396719822676324410408179759979248046875) * (26239903274519021728323184035185904538025922429171090687708402669338006276087447867593762717207889556008949858601374192295938102117635457024000000000000000000000 : Int) = (1150104913062011191645633182651720085681678118570188650593734669643100234660026921027340116154703545876783432970552708672708601243836123069114199252698989601517 : Int) * 17311951980002700286103273882458940430114108047561672171048815332171917586608592287429134722065642396719822676324410408179759979248046875 * 18742788053227872663087988596561360384304230306550779062648859049527147340062462762566973369434206825720678470429552994497098644369739612160000000000000000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G005082F00LogY * q11EdgeS003G005082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G005082F00LogY * q11EdgeS003G005082F00LogP6) / ((1 : Rat) - (q11EdgeS003G005082F00LogY ^ 2))))) = N3.frac (1150104913062011191645633182651720085681678118570188650593734669643100234660026921027340116154703545876783432970552708672708601243836123069114199252698989601517) (26239903274519021728323184035185904538025922429171090687708402669338006276087447867593762717207889556008949858601374192295938102117635457024000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (26239903274519021728323184035185904538025922429171090687708402669338006276087447867593762717207889556008949858601374192295938102117635457024000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1148775377399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (26239903274519021728323184035185904538025922429171090687708402669338006276087447867593762717207889556008949858601374192295938102117635457024000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((1150104913062011191645633182651720085681678118570188650593734669643100234660026921027340116154703545876783432970552708672708601243836123069114199252698989601517 : Int) * 1148775377399 + (1 : Int) * 26239903274519021728323184035185904538025922429171090687708402669338006276087447867593762717207889556008949858601374192295938102117635457024000000000000000000000) * (26239903274519021728323184035185904538025922429171090687708402669338006276087447867593762717207889556008949858601374192295938102117635457024000000000000000000000 : Int) = (1150104913084852822647448440882658731575932330833147427204290920118946270076466246523892917873110498493390147950641344905330436361285568445114199252698989601517 : Int) * 26239903274519021728323184035185904538025922429171090687708402669338006276087447867593762717207889556008949858601374192295938102117635457024000000000000000000000 * 1148775377399 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G005082F00LogY * q11EdgeS003G005082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G005082F00LogY * q11EdgeS003G005082F00LogP6) / ((1 : Rat) - (q11EdgeS003G005082F00LogY ^ 2))))) + ((q11EdgeS003G005082F00LogUp - q11EdgeS003G005082F00LogDown) / q11EdgeS003G005082F00LogDown)) = N3.frac (1150104913084852822647448440882658731575932330833147427204290920118946270076466246523892917873110498493390147950641344905330436361285568445114199252698989601517) (26239903274519021728323184035185904538025922429171090687708402669338006276087447867593762717207889556008949858601374192295938102117635457024000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G005082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (26239903274519021728323184035185904538025922429171090687708402669338006276087447867593762717207889556008949858601374192295938102117635457024000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (26239903274519021728323184035185904538025922429171090687708402669338006276087447867593762717207889556008949858601374192295938102117635457024000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((1150104913084852822647448440882658731575932330833147427204290920118946270076466246523892917873110498493390147950641344905330436361285568445114199252698989601517 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 26239903274519021728323184035185904538025922429171090687708402669338006276087447867593762717207889556008949858601374192295938102117635457024000000000000000000000) * (26239903274519021728323184035185904538025922429171090687708402669338006276087447867593762717207889556008949858601374192295938102117635457024000000000000000000000 : Int) = (55714449831780462399132106919090821507076932373960627614853528530955540647476435211455818748875670136432089547114071350704833561648905381602209777266193553957613 : Int) * 26239903274519021728323184035185904538025922429171090687708402669338006276087447867593762717207889556008949858601374192295938102117635457024000000000000000000000 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G005082F00LogY * q11EdgeS003G005082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G005082F00LogY * q11EdgeS003G005082F00LogP6) / ((1 : Rat) - (q11EdgeS003G005082F00LogY ^ 2))))) + ((q11EdgeS003G005082F00LogUp - q11EdgeS003G005082F00LogDown) / q11EdgeS003G005082F00LogDown)) + ((q11EdgeS003G005082F00LogK : Rat) * L2.hi)) = N3.frac (55714449831780462399132106919090821507076932373960627614853528530955540647476435211455818748875670136432089547114071350704833561648905381602209777266193553957613) (26239903274519021728323184035185904538025922429171090687708402669338006276087447867593762717207889556008949858601374192295938102117635457024000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (131199516372595108641615920175929522690129612145855453438542013346690031380437239337968813586039447780044749293006870961479690510588177285120000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2334562166036 : Int) * 131199516372595108641615920175929522690129612145855453438542013346690031380437239337968813586039447780044749293006870961479690510588177285120000000000000000000000 ≤ (278572249158788103840116935719472619777465685044370007047443652306059810271136343239788178303008706487571260253353199911404617874736446030644053270909533222818143 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 119272287921884186003197190635829278305323893521774922237297069428472039207133313341470368527106267469406697584054187993085487023695837367877981857127715955539968 rfl
  have hInt114 : (278572249158788103840116935719472619777465685044370007047443652306059810271136343239788178303008706487571260253353199911404617874736446030644053270909533222818143 : Int) * 1099511627776 < ((2334562166036 : Int)+1) * 131199516372595108641615920175929522690129612145855453438542013346690031380437239337968813586039447780044749293006870961479690510588177285120000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11927228450710922638418729540100244384805718624080531201244943918217992173303925996498445058933180310638051708952682968394203486892339917242018142872284044460031 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G005082F00LogY * q11EdgeS003G005082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G005082F00LogY * q11EdgeS003G005082F00LogP6) / ((1 : Rat) - (q11EdgeS003G005082F00LogY ^ 2))))) + ((q11EdgeS003G005082F00LogK : Rat) * L2.lo))) = N3.frac (2334562166036) 1099511627776 := root129_rdn_cert (2334562166036 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (26239903274519021728323184035185904538025922429171090687708402669338006276087447867593762717207889556008949858601374192295938102117635457024000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2334562166038 : Int)-1) * 26239903274519021728323184035185904538025922429171090687708402669338006276087447867593762717207889556008949858601374192295938102117635457024000000000000000000000 < (55714449831780462399132106919090821507076932373960627614853528530955540647476435211455818748875670136432089547114071350704833561648905381602209777266193553957613 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22729193311265215125838164962322119853519434583891083313055885203135734552578567007242506849554567974238224256921900483117673607350249226686873767413556537458687 rfl
  have hInt118 : (55714449831780462399132106919090821507076932373960627614853528530955540647476435211455818748875670136432089547114071350704833561648905381602209777266193553957613 : Int) * 1099511627776 ≤ (2334562166038 : Int) * 26239903274519021728323184035185904538025922429171090687708402669338006276087447867593762717207889556008949858601374192295938102117635457024000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3510709963253806602485019072863784684506487845280007374652517466202271723508880860351255867653321581770725601679473709178264494767386230337126232586443462541312 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G005082F00LogY * q11EdgeS003G005082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G005082F00LogY * q11EdgeS003G005082F00LogP6) / ((1 : Rat) - (q11EdgeS003G005082F00LogY ^ 2))))) + ((q11EdgeS003G005082F00LogUp - q11EdgeS003G005082F00LogDown) / q11EdgeS003G005082F00LogDown)) + ((q11EdgeS003G005082F00LogK : Rat) * L2.hi))) = N3.frac (2334562166038) 1099511627776 := root129_rup_cert (2334562166038 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G005082F00LogPositive.lo = N3.frac (583640541509) (274877906944) := rfl
  have hBridge121 : q11EdgeS003G005082F00LogPositive.hi = N3.frac (1167281083019) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2334562166036 : Int) * 274877906944 = (583640541509 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G005082F00LogY * q11EdgeS003G005082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G005082F00LogY * q11EdgeS003G005082F00LogP6) / ((1 : Rat) - (q11EdgeS003G005082F00LogY ^ 2))))) + ((q11EdgeS003G005082F00LogK : Rat) * L2.lo))) = q11EdgeS003G005082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2334562166038 : Int) * 549755813888 = (1167281083019 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G005082F00LogY * q11EdgeS003G005082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G005082F00LogY * q11EdgeS003G005082F00LogP6) / ((1 : Rat) - (q11EdgeS003G005082F00LogY ^ 2))))) + ((q11EdgeS003G005082F00LogUp - q11EdgeS003G005082F00LogDown) / q11EdgeS003G005082F00LogDown)) + ((q11EdgeS003G005082F00LogK : Rat) * L2.hi))) = q11EdgeS003G005082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G005082F00LogValue : QI := ⟨((583640541509 : Rat) / 274877906944), ((1167281083019 : Rat) / 549755813888)⟩
theorem q11EdgeS003G005082F00LogValue_exact : logI q11EdgeS003G005082F00LogArgument = q11EdgeS003G005082F00LogValue := by
  refine q11LogI082_exact q11EdgeS003G005082F00LogArgument q11EdgeS003G005082F00LogK q11EdgeS003G005082F00LogPositive q11EdgeS003G005082F00LogValue q11EdgeS003G005082F00LogK_exact q11EdgeS003G005082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G005082F00LogArgument = N3.frac (21287547418446421132605891477402223904121) (2546832302238645700942492969128025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2546832302238645700942492969128025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2546832302238645700942492969128024999999 rfl
  have hInt7 : (0 : Int) * 2546832302238645700942492969128025000000 < (21287547418446421132605891477402223904121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21287547418446421132605891477402223904120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G005082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G005082F00LogPositive.lo = N3.frac (583640541509) (274877906944) := rfl
  have hBridge10 : q11EdgeS003G005082F00LogPositive.hi = N3.frac (1167281083019) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G005082F00LogValue.lo = N3.frac (583640541509) (274877906944) := rfl
  have hBridge12 : q11EdgeS003G005082F00LogValue.hi = N3.frac (1167281083019) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (583640541509 : Int) * 274877906944 = (583640541509 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS003G005082F00LogPositive.lo = q11EdgeS003G005082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1167281083019 : Int) * 549755813888 = (1167281083019 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G005082F00LogPositive.hi = q11EdgeS003G005082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G005082F00AtanMagnitude : Rat := ((6927764728201731809 : Rat) / 526458405000000000)
def q11EdgeS003G005082F00AtanReduced : Rat := ((526458405000000000 : Rat) / 6927764728201731809)
def q11EdgeS003G005082F00AtanRatio : Rat := ((526458405000000000 : Rat) / 6927764728201731809)
def q11EdgeS003G005082F00AtanDown : Rat := ((41777338041 : Rat) / 549755813888)
def q11EdgeS003G005082F00AtanUp : Rat := ((83554676083 : Rat) / 1099511627776)
def q11EdgeS003G005082F00AtanIndex : Nat := 0
theorem q11EdgeS003G005082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G005082F00AtanArgument = q11EdgeS003G005082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS003G005082F00AtanArgument = N3.frac (6927764728201731809) (526458405000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (526458405000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 526458404999999999 rfl
  have hInt5 : (0 : Int) * 526458405000000000 ≤ (6927764728201731809 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6927764728201731809 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G005082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G005082F00AtanMagnitude = N3.frac (6927764728201731809) (526458405000000000) := rfl
  have hInt8 : (526458405000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (526458405000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6927764728201731809 : Int) * 526458405000000000 = (6927764728201731809 : Int) * 526458405000000000 := rfl
  have hBridge11 : q11EdgeS003G005082F00AtanArgument = q11EdgeS003G005082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G005082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS003G005082F00AtanMagnitude = q11EdgeS003G005082F00AtanReduced := by
  have hBridge1 : q11EdgeS003G005082F00AtanMagnitude = N3.frac (6927764728201731809) (526458405000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (526458405000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 526458404999999999 rfl
  have hInt5 : (1 : Int) * 526458405000000000 < (6927764728201731809 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6401306323201731808 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G005082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (526458405000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6927764728201731809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6927764728201731809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 526458405000000000 * (6927764728201731809 : Int) = (526458405000000000 : Int) * 1 * (6927764728201731809 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G005082F00AtanMagnitude) = N3.frac (526458405000000000) (6927764728201731809) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G005082F00AtanReduced = N3.frac (526458405000000000) (6927764728201731809) := rfl
  have hInt14 : (6927764728201731809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (6927764728201731809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (526458405000000000 : Int) * 6927764728201731809 = (526458405000000000 : Int) * 6927764728201731809 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G005082F00AtanMagnitude) = q11EdgeS003G005082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G005082F00AtanIndex_exact : atIdx q11EdgeS003G005082F00AtanReduced = q11EdgeS003G005082F00AtanIndex := by
  have hBridge1 : q11EdgeS003G005082F00AtanReduced = N3.frac (526458405000000000) (6927764728201731809) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (6927764728201731809 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6927764728201731808 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (526458405000000000 : Int) * 8 < (1 : Int) * 6927764728201731809 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2716097488201731808 rfl
  have hBridge13 : q11EdgeS003G005082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G005082F00AtanIndex]
theorem q11EdgeS003G005082F00AtanRatio_exact : (q11EdgeS003G005082F00AtanReduced - (q11EdgeS003G005082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS003G005082F00AtanReduced * ((q11EdgeS003G005082F00AtanIndex : Rat) / 4)) = q11EdgeS003G005082F00AtanRatio := by
  have hBridge1 : q11EdgeS003G005082F00AtanReduced = N3.frac (526458405000000000) (6927764728201731809) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G005082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G005082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G005082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G005082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (6927764728201731809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6927764728201731809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((526458405000000000 : Int) * 1 - (0 : Int) * 6927764728201731809) * (6927764728201731809 : Int) = (526458405000000000 : Int) * 6927764728201731809 * 1 := rfl
  have hBridge16 : (q11EdgeS003G005082F00AtanReduced - ((q11EdgeS003G005082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (526458405000000000) (6927764728201731809) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (6927764728201731809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (526458405000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6927764728201731809 * 1 := rfl
  have hBridge22 : (q11EdgeS003G005082F00AtanReduced * ((q11EdgeS003G005082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G005082F00AtanReduced * ((q11EdgeS003G005082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (6927764728201731809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6927764728201731809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (526458405000000000 : Int) * 1 * (6927764728201731809 : Int) = (526458405000000000 : Int) * 6927764728201731809 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G005082F00AtanReduced - ((q11EdgeS003G005082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G005082F00AtanReduced * ((q11EdgeS003G005082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (526458405000000000) (6927764728201731809) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G005082F00AtanRatio = N3.frac (526458405000000000) (6927764728201731809) := rfl
  have hInt35 : (6927764728201731809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (6927764728201731809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (526458405000000000 : Int) * 6927764728201731809 = (526458405000000000 : Int) * 6927764728201731809 := rfl
  have hBridge38 : ((q11EdgeS003G005082F00AtanReduced - ((q11EdgeS003G005082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G005082F00AtanReduced * ((q11EdgeS003G005082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G005082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G005082F00AtanDown_exact : rdn q11EdgeS003G005082F00AtanRatio = q11EdgeS003G005082F00AtanDown := by
  have hBridge1 : q11EdgeS003G005082F00AtanRatio = N3.frac (526458405000000000) (6927764728201731809) := rfl
  have hInt2 : 0 < (6927764728201731809 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (83554676082 : Int) * 6927764728201731809 ≤ (526458405000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 706185627569107662 rfl
  have hInt4 : (526458405000000000 : Int) * 1099511627776 < ((83554676082 : Int)+1) * 6927764728201731809 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6221579100632624146 rfl
  have hBridge5 : (rdn q11EdgeS003G005082F00AtanRatio) = N3.frac (83554676082) 1099511627776 := root129_rdn_cert (83554676082 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G005082F00AtanDown = N3.frac (41777338041) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (83554676082 : Int) * 549755813888 = (41777338041 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G005082F00AtanRatio) = q11EdgeS003G005082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G005082F00AtanUp_exact : rup q11EdgeS003G005082F00AtanRatio = q11EdgeS003G005082F00AtanUp := by
  have hBridge1 : q11EdgeS003G005082F00AtanRatio = N3.frac (526458405000000000) (6927764728201731809) := rfl
  have hInt2 : 0 < (6927764728201731809 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((83554676083 : Int)-1) * 6927764728201731809 < (526458405000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 706185627569107661 rfl
  have hInt4 : (526458405000000000 : Int) * 1099511627776 ≤ (83554676083 : Int) * 6927764728201731809 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6221579100632624147 rfl
  have hBridge5 : (rup q11EdgeS003G005082F00AtanRatio) = N3.frac (83554676083) 1099511627776 := root129_rup_cert (83554676083 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G005082F00AtanUp = N3.frac (83554676083) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (83554676083 : Int) * 1099511627776 = (83554676083 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G005082F00AtanRatio) = q11EdgeS003G005082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G005082F00AtanH0 : Rat := ((969003009179094434189189109621266209355895086206209763482590976145837236522851378206296584325051264355402190834771548813 : Rat) / (385 * 2 ^ 390))
def q11EdgeS003G005082F00AtanH1 : Rat := ((3201239515886667604922497446111371579374345633666792585727400972269787569544373016428758004386601 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS003G005082F00AtanH2 : Rat := ((2117008608457644734079726210830792570298711868728168426400874074427485613 : Rat) / (385 * 2 ^ 234))
def q11EdgeS003G005082F00AtanH3 : Rat := ((1000290656973124133815078419330685589391181899431 : Rat) / (77 * 2 ^ 156))
def q11EdgeS003G005082F00AtanH4 : Rat := ((3308837890176102358982855 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G005082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G005082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G005082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G005082F00AtanP1 : Rat := ((1745345973791985717681 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G005082F00AtanP2 : Rat := ((3046232568231894895683337874236688636017761 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G005082F00AtanP3 : Rat := ((5316729748197558173114541922189713934969414687283916431447732241 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G005082F00AtanP4 : Rat := ((9279532859756686191220868137539364281683833652440876305188884766380176149728307453121 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G005082F00AtanP5 : Rat := ((16195995315446763495350871593610701231509895962507433118216345969348252715924558285844396523154456448332401 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G005082F00AtanP6 : Rat := ((28267615215368870335956266929962662070096585016770342860565826066804434789484908331047169087770221342583661975017167901630882081 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G005082F00AtanH6_exact : hsum (-q11EdgeS003G005082F00AtanDown ^ 2) 6 0 = q11EdgeS003G005082F00AtanH6 := by
  have hBridge1 : q11EdgeS003G005082F00AtanDown = N3.frac (41777338041) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41777338041 : Int) * (41777338041 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1745345973791985717681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G005082F00AtanDown * q11EdgeS003G005082F00AtanDown) = N3.frac (1745345973791985717681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082F00AtanDown ^ 2) = (q11EdgeS003G005082F00AtanDown * q11EdgeS003G005082F00AtanDown) := pow_two q11EdgeS003G005082F00AtanDown
  have hBridge8 : (q11EdgeS003G005082F00AtanDown ^ 2) = N3.frac (1745345973791985717681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G005082F00AtanDown ^ 2)) = N3.frac (-1745345973791985717681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1745345973791985717681) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G005082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G005082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G005082F00AtanH5_exact : hsum (-q11EdgeS003G005082F00AtanDown ^ 2) 5 1 = q11EdgeS003G005082F00AtanH5 := by
  have hBridge1 : q11EdgeS003G005082F00AtanDown = N3.frac (41777338041) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41777338041 : Int) * (41777338041 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1745345973791985717681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G005082F00AtanDown * q11EdgeS003G005082F00AtanDown) = N3.frac (1745345973791985717681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082F00AtanDown ^ 2) = (q11EdgeS003G005082F00AtanDown * q11EdgeS003G005082F00AtanDown) := pow_two q11EdgeS003G005082F00AtanDown
  have hBridge8 : (q11EdgeS003G005082F00AtanDown ^ 2) = N3.frac (1745345973791985717681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G005082F00AtanDown ^ 2)) = N3.frac (-1745345973791985717681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1745345973791985717681) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G005082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G005082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1745345973791985717681 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G005082F00AtanDown ^ 2)) * q11EdgeS003G005082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G005082F00AtanDown ^ 2)) * q11EdgeS003G005082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G005082F00AtanDown ^ 2)) * q11EdgeS003G005082F00AtanH6)) = q11EdgeS003G005082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G005082F00AtanDown ^ 2) 5 0 q11EdgeS003G005082F00AtanH6 q11EdgeS003G005082F00AtanH5 q11EdgeS003G005082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e04f4c171be3123f : q11EdgeS003G005082F00AtanH4 = N3.frac (3308837890176102358982855) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G005082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082F00AtanH4_exact : hsum (-q11EdgeS003G005082F00AtanDown ^ 2) 4 2 = q11EdgeS003G005082F00AtanH4 := by
  have hBridge1 : q11EdgeS003G005082F00AtanDown = N3.frac (41777338041) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41777338041 : Int) * (41777338041 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1745345973791985717681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G005082F00AtanDown * q11EdgeS003G005082F00AtanDown) = N3.frac (1745345973791985717681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082F00AtanDown ^ 2) = (q11EdgeS003G005082F00AtanDown * q11EdgeS003G005082F00AtanDown) := pow_two q11EdgeS003G005082F00AtanDown
  have hBridge8 : (q11EdgeS003G005082F00AtanDown ^ 2) = N3.frac (1745345973791985717681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G005082F00AtanDown ^ 2)) = N3.frac (-1745345973791985717681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1745345973791985717681) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G005082F00AtanH4 = N3.frac (3308837890176102358982855) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e04f4c171be3123f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G005082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1745345973791985717681 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1745345973791985717681 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G005082F00AtanDown ^ 2)) * q11EdgeS003G005082F00AtanH5) = N3.frac (-1745345973791985717681) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1745345973791985717681 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3308837890176102358982855 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G005082F00AtanDown ^ 2)) * q11EdgeS003G005082F00AtanH5)) = N3.frac (3308837890176102358982855) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3308837890176102358982855 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3308837890176102358982855 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G005082F00AtanDown ^ 2)) * q11EdgeS003G005082F00AtanH5)) = q11EdgeS003G005082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G005082F00AtanDown ^ 2) 4 1 q11EdgeS003G005082F00AtanH5 q11EdgeS003G005082F00AtanH4 q11EdgeS003G005082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a1b4b39dc85a2109 : q11EdgeS003G005082F00AtanH3 = N3.frac (1000290656973124133815078419330685589391181899431) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G005082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082F00AtanH3_exact : hsum (-q11EdgeS003G005082F00AtanDown ^ 2) 3 3 = q11EdgeS003G005082F00AtanH3 := by
  have hBridge1 : q11EdgeS003G005082F00AtanDown = N3.frac (41777338041) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41777338041 : Int) * (41777338041 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1745345973791985717681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G005082F00AtanDown * q11EdgeS003G005082F00AtanDown) = N3.frac (1745345973791985717681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082F00AtanDown ^ 2) = (q11EdgeS003G005082F00AtanDown * q11EdgeS003G005082F00AtanDown) := pow_two q11EdgeS003G005082F00AtanDown
  have hBridge8 : (q11EdgeS003G005082F00AtanDown ^ 2) = N3.frac (1745345973791985717681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G005082F00AtanDown ^ 2)) = N3.frac (-1745345973791985717681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1745345973791985717681) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G005082F00AtanH3 = N3.frac (1000290656973124133815078419330685589391181899431) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a1b4b39dc85a2109
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G005082F00AtanH4 = N3.frac (3308837890176102358982855) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e04f4c171be3123f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1745345973791985717681 : Int) * (3308837890176102358982855 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-641674098838803207136414737394140946038817695 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G005082F00AtanDown ^ 2)) * q11EdgeS003G005082F00AtanH4) = N3.frac (-641674098838803207136414737394140946038817695) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-641674098838803207136414737394140946038817695 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1000290656973124133815078419330685589391181899431 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G005082F00AtanDown ^ 2)) * q11EdgeS003G005082F00AtanH4)) = N3.frac (1000290656973124133815078419330685589391181899431) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1000290656973124133815078419330685589391181899431 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1000290656973124133815078419330685589391181899431 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G005082F00AtanDown ^ 2)) * q11EdgeS003G005082F00AtanH4)) = q11EdgeS003G005082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G005082F00AtanDown ^ 2) 3 2 q11EdgeS003G005082F00AtanH4 q11EdgeS003G005082F00AtanH3 q11EdgeS003G005082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_485dd5aadce4bb16 : q11EdgeS003G005082F00AtanH2 = N3.frac (2117008608457644734079726210830792570298711868728168426400874074427485613) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G005082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082F00AtanH2_exact : hsum (-q11EdgeS003G005082F00AtanDown ^ 2) 2 4 = q11EdgeS003G005082F00AtanH2 := by
  have hBridge1 : q11EdgeS003G005082F00AtanDown = N3.frac (41777338041) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41777338041 : Int) * (41777338041 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1745345973791985717681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G005082F00AtanDown * q11EdgeS003G005082F00AtanDown) = N3.frac (1745345973791985717681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082F00AtanDown ^ 2) = (q11EdgeS003G005082F00AtanDown * q11EdgeS003G005082F00AtanDown) := pow_two q11EdgeS003G005082F00AtanDown
  have hBridge8 : (q11EdgeS003G005082F00AtanDown ^ 2) = N3.frac (1745345973791985717681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G005082F00AtanDown ^ 2)) = N3.frac (-1745345973791985717681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1745345973791985717681) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G005082F00AtanH2 = N3.frac (2117008608457644734079726210830792570298711868728168426400874074427485613) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_485dd5aadce4bb16
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G005082F00AtanH3 = N3.frac (1000290656973124133815078419330685589391181899431) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a1b4b39dc85a2109
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1745345973791985717681 : Int) * (1000290656973124133815078419330685589391181899431 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-1745853270769782490035718950106253811245938940062126517836677300539511 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G005082F00AtanDown ^ 2)) * q11EdgeS003G005082F00AtanH3) = N3.frac (-1745853270769782490035718950106253811245938940062126517836677300539511) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-1745853270769782490035718950106253811245938940062126517836677300539511 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2117008608457644734079726210830792570298711868728168426400874074427485613 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G005082F00AtanDown ^ 2)) * q11EdgeS003G005082F00AtanH3)) = N3.frac (2117008608457644734079726210830792570298711868728168426400874074427485613) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2117008608457644734079726210830792570298711868728168426400874074427485613 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2117008608457644734079726210830792570298711868728168426400874074427485613 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G005082F00AtanDown ^ 2)) * q11EdgeS003G005082F00AtanH3)) = q11EdgeS003G005082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G005082F00AtanDown ^ 2) 2 3 q11EdgeS003G005082F00AtanH3 q11EdgeS003G005082F00AtanH2 q11EdgeS003G005082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2eb61a04bb65f4a2 : q11EdgeS003G005082F00AtanH1 = N3.frac (3201239515886667604922497446111371579374345633666792585727400972269787569544373016428758004386601) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G005082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082F00AtanH1_exact : hsum (-q11EdgeS003G005082F00AtanDown ^ 2) 1 5 = q11EdgeS003G005082F00AtanH1 := by
  have hBridge1 : q11EdgeS003G005082F00AtanDown = N3.frac (41777338041) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41777338041 : Int) * (41777338041 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1745345973791985717681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G005082F00AtanDown * q11EdgeS003G005082F00AtanDown) = N3.frac (1745345973791985717681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082F00AtanDown ^ 2) = (q11EdgeS003G005082F00AtanDown * q11EdgeS003G005082F00AtanDown) := pow_two q11EdgeS003G005082F00AtanDown
  have hBridge8 : (q11EdgeS003G005082F00AtanDown ^ 2) = N3.frac (1745345973791985717681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G005082F00AtanDown ^ 2)) = N3.frac (-1745345973791985717681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1745345973791985717681) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G005082F00AtanH1 = N3.frac (3201239515886667604922497446111371579374345633666792585727400972269787569544373016428758004386601) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_2eb61a04bb65f4a2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G005082F00AtanH2 = N3.frac (2117008608457644734079726210830792570298711868728168426400874074427485613) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_485dd5aadce4bb16
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1745345973791985717681 : Int) * (2117008608457644734079726210830792570298711868728168426400874074427485613 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-3694912451254524559796888894227135159125988136214081358589023581365854976806145251404107223453 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G005082F00AtanDown ^ 2)) * q11EdgeS003G005082F00AtanH2) = N3.frac (-3694912451254524559796888894227135159125988136214081358589023581365854976806145251404107223453) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-3694912451254524559796888894227135159125988136214081358589023581365854976806145251404107223453 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3201239515886667604922497446111371579374345633666792585727400972269787569544373016428758004386601 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G005082F00AtanDown ^ 2)) * q11EdgeS003G005082F00AtanH2)) = N3.frac (3201239515886667604922497446111371579374345633666792585727400972269787569544373016428758004386601) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3201239515886667604922497446111371579374345633666792585727400972269787569544373016428758004386601 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3201239515886667604922497446111371579374345633666792585727400972269787569544373016428758004386601 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G005082F00AtanDown ^ 2)) * q11EdgeS003G005082F00AtanH2)) = q11EdgeS003G005082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G005082F00AtanDown ^ 2) 1 4 q11EdgeS003G005082F00AtanH2 q11EdgeS003G005082F00AtanH1 q11EdgeS003G005082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_965b88e84ae87c37 : q11EdgeS003G005082F00AtanH0 = N3.frac (969003009179094434189189109621266209355895086206209763482590976145837236522851378206296584325051264355402190834771548813) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G005082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082F00AtanH0_exact : hsum (-q11EdgeS003G005082F00AtanDown ^ 2) 0 6 = q11EdgeS003G005082F00AtanH0 := by
  have hBridge1 : q11EdgeS003G005082F00AtanDown = N3.frac (41777338041) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41777338041 : Int) * (41777338041 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1745345973791985717681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G005082F00AtanDown * q11EdgeS003G005082F00AtanDown) = N3.frac (1745345973791985717681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082F00AtanDown ^ 2) = (q11EdgeS003G005082F00AtanDown * q11EdgeS003G005082F00AtanDown) := pow_two q11EdgeS003G005082F00AtanDown
  have hBridge8 : (q11EdgeS003G005082F00AtanDown ^ 2) = N3.frac (1745345973791985717681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G005082F00AtanDown ^ 2)) = N3.frac (-1745345973791985717681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1745345973791985717681) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G005082F00AtanH0 = N3.frac (969003009179094434189189109621266209355895086206209763482590976145837236522851378206296584325051264355402190834771548813) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_965b88e84ae87c37
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G005082F00AtanH1 = N3.frac (3201239515886667604922497446111371579374345633666792585727400972269787569544373016428758004386601) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_2eb61a04bb65f4a2
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1745345973791985717681 : Int) * (3201239515886667604922497446111371579374345633666792585727400972269787569544373016428758004386601 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-1862423500065533601366438446272434801269689418058842415654973334777347926839891258950936195313057034073122846388397427 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G005082F00AtanDown ^ 2)) * q11EdgeS003G005082F00AtanH1) = N3.frac (-1862423500065533601366438446272434801269689418058842415654973334777347926839891258950936195313057034073122846388397427) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-1862423500065533601366438446272434801269689418058842415654973334777347926839891258950936195313057034073122846388397427 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (969003009179094434189189109621266209355895086206209763482590976145837236522851378206296584325051264355402190834771548813 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G005082F00AtanDown ^ 2)) * q11EdgeS003G005082F00AtanH1)) = N3.frac (969003009179094434189189109621266209355895086206209763482590976145837236522851378206296584325051264355402190834771548813) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (969003009179094434189189109621266209355895086206209763482590976145837236522851378206296584325051264355402190834771548813 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (969003009179094434189189109621266209355895086206209763482590976145837236522851378206296584325051264355402190834771548813 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G005082F00AtanDown ^ 2)) * q11EdgeS003G005082F00AtanH1)) = q11EdgeS003G005082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G005082F00AtanDown ^ 2) 0 5 q11EdgeS003G005082F00AtanH1 q11EdgeS003G005082F00AtanH0 q11EdgeS003G005082F00AtanH1_exact hBridge33
theorem q11EdgeS003G005082F00AtanP0_exact : (q11EdgeS003G005082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G005082F00AtanP0 := by
  have hBridge1 : q11EdgeS003G005082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G005082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_7d4ddb0412e998aa : q11EdgeS003G005082F00AtanP1 = N3.frac (1745345973791985717681) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G005082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082F00AtanP1_exact : (q11EdgeS003G005082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G005082F00AtanP1 := by
  have hBridge1 : q11EdgeS003G005082F00AtanP1 = N3.frac (1745345973791985717681) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_7d4ddb0412e998aa
  have hBridge2 : q11EdgeS003G005082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G005082F00AtanDown = N3.frac (41777338041) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (41777338041 : Int) * (41777338041 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1745345973791985717681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G005082F00AtanDown * q11EdgeS003G005082F00AtanDown) = N3.frac (1745345973791985717681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082F00AtanDown ^ 2) = (q11EdgeS003G005082F00AtanDown * q11EdgeS003G005082F00AtanDown) := pow_two q11EdgeS003G005082F00AtanDown
  have hBridge10 : (q11EdgeS003G005082F00AtanDown ^ 2) = N3.frac (1745345973791985717681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1745345973791985717681 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1745345973791985717681 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G005082F00AtanP0 * (q11EdgeS003G005082F00AtanDown ^ 2)) = N3.frac (1745345973791985717681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1745345973791985717681 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1745345973791985717681 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G005082F00AtanP0 * (q11EdgeS003G005082F00AtanDown ^ 2)) = q11EdgeS003G005082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082F00AtanDown ^ 2) 0 q11EdgeS003G005082F00AtanP0 q11EdgeS003G005082F00AtanP1 q11EdgeS003G005082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_730a9b963cd8bdd9 : q11EdgeS003G005082F00AtanP2 = N3.frac (3046232568231894895683337874236688636017761) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G005082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082F00AtanP2_exact : (q11EdgeS003G005082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G005082F00AtanP2 := by
  have hBridge1 : q11EdgeS003G005082F00AtanP2 = N3.frac (3046232568231894895683337874236688636017761) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_730a9b963cd8bdd9
  have hBridge2 : q11EdgeS003G005082F00AtanP1 = N3.frac (1745345973791985717681) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_7d4ddb0412e998aa
  have hBridge3 : q11EdgeS003G005082F00AtanDown = N3.frac (41777338041) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (41777338041 : Int) * (41777338041 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1745345973791985717681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G005082F00AtanDown * q11EdgeS003G005082F00AtanDown) = N3.frac (1745345973791985717681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082F00AtanDown ^ 2) = (q11EdgeS003G005082F00AtanDown * q11EdgeS003G005082F00AtanDown) := pow_two q11EdgeS003G005082F00AtanDown
  have hBridge10 : (q11EdgeS003G005082F00AtanDown ^ 2) = N3.frac (1745345973791985717681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1745345973791985717681 : Int) * (1745345973791985717681 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (3046232568231894895683337874236688636017761 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G005082F00AtanP1 * (q11EdgeS003G005082F00AtanDown ^ 2)) = N3.frac (3046232568231894895683337874236688636017761) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3046232568231894895683337874236688636017761 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (3046232568231894895683337874236688636017761 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G005082F00AtanP1 * (q11EdgeS003G005082F00AtanDown ^ 2)) = q11EdgeS003G005082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082F00AtanDown ^ 2) 1 q11EdgeS003G005082F00AtanP1 q11EdgeS003G005082F00AtanP2 q11EdgeS003G005082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0f5930e5d862de7d : q11EdgeS003G005082F00AtanP3 = N3.frac (5316729748197558173114541922189713934969414687283916431447732241) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G005082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082F00AtanP3_exact : (q11EdgeS003G005082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G005082F00AtanP3 := by
  have hBridge1 : q11EdgeS003G005082F00AtanP3 = N3.frac (5316729748197558173114541922189713934969414687283916431447732241) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_0f5930e5d862de7d
  have hBridge2 : q11EdgeS003G005082F00AtanP2 = N3.frac (3046232568231894895683337874236688636017761) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_730a9b963cd8bdd9
  have hBridge3 : q11EdgeS003G005082F00AtanDown = N3.frac (41777338041) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (41777338041 : Int) * (41777338041 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1745345973791985717681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G005082F00AtanDown * q11EdgeS003G005082F00AtanDown) = N3.frac (1745345973791985717681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082F00AtanDown ^ 2) = (q11EdgeS003G005082F00AtanDown * q11EdgeS003G005082F00AtanDown) := pow_two q11EdgeS003G005082F00AtanDown
  have hBridge10 : (q11EdgeS003G005082F00AtanDown ^ 2) = N3.frac (1745345973791985717681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3046232568231894895683337874236688636017761 : Int) * (1745345973791985717681 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (5316729748197558173114541922189713934969414687283916431447732241 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G005082F00AtanP2 * (q11EdgeS003G005082F00AtanDown ^ 2)) = N3.frac (5316729748197558173114541922189713934969414687283916431447732241) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5316729748197558173114541922189713934969414687283916431447732241 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (5316729748197558173114541922189713934969414687283916431447732241 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G005082F00AtanP2 * (q11EdgeS003G005082F00AtanDown ^ 2)) = q11EdgeS003G005082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082F00AtanDown ^ 2) 2 q11EdgeS003G005082F00AtanP2 q11EdgeS003G005082F00AtanP3 q11EdgeS003G005082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c0c6230de869c4b8 : q11EdgeS003G005082F00AtanP4 = N3.frac (9279532859756686191220868137539364281683833652440876305188884766380176149728307453121) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G005082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082F00AtanP4_exact : (q11EdgeS003G005082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G005082F00AtanP4 := by
  have hBridge1 : q11EdgeS003G005082F00AtanP4 = N3.frac (9279532859756686191220868137539364281683833652440876305188884766380176149728307453121) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c0c6230de869c4b8
  have hBridge2 : q11EdgeS003G005082F00AtanP3 = N3.frac (5316729748197558173114541922189713934969414687283916431447732241) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_0f5930e5d862de7d
  have hBridge3 : q11EdgeS003G005082F00AtanDown = N3.frac (41777338041) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (41777338041 : Int) * (41777338041 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1745345973791985717681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G005082F00AtanDown * q11EdgeS003G005082F00AtanDown) = N3.frac (1745345973791985717681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082F00AtanDown ^ 2) = (q11EdgeS003G005082F00AtanDown * q11EdgeS003G005082F00AtanDown) := pow_two q11EdgeS003G005082F00AtanDown
  have hBridge10 : (q11EdgeS003G005082F00AtanDown ^ 2) = N3.frac (1745345973791985717681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5316729748197558173114541922189713934969414687283916431447732241 : Int) * (1745345973791985717681 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (9279532859756686191220868137539364281683833652440876305188884766380176149728307453121 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G005082F00AtanP3 * (q11EdgeS003G005082F00AtanDown ^ 2)) = N3.frac (9279532859756686191220868137539364281683833652440876305188884766380176149728307453121) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9279532859756686191220868137539364281683833652440876305188884766380176149728307453121 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (9279532859756686191220868137539364281683833652440876305188884766380176149728307453121 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G005082F00AtanP3 * (q11EdgeS003G005082F00AtanDown ^ 2)) = q11EdgeS003G005082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082F00AtanDown ^ 2) 3 q11EdgeS003G005082F00AtanP3 q11EdgeS003G005082F00AtanP4 q11EdgeS003G005082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c9e7063de0253170 : q11EdgeS003G005082F00AtanP5 = N3.frac (16195995315446763495350871593610701231509895962507433118216345969348252715924558285844396523154456448332401) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G005082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082F00AtanP5_exact : (q11EdgeS003G005082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G005082F00AtanP5 := by
  have hBridge1 : q11EdgeS003G005082F00AtanP5 = N3.frac (16195995315446763495350871593610701231509895962507433118216345969348252715924558285844396523154456448332401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c9e7063de0253170
  have hBridge2 : q11EdgeS003G005082F00AtanP4 = N3.frac (9279532859756686191220868137539364281683833652440876305188884766380176149728307453121) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c0c6230de869c4b8
  have hBridge3 : q11EdgeS003G005082F00AtanDown = N3.frac (41777338041) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (41777338041 : Int) * (41777338041 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1745345973791985717681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G005082F00AtanDown * q11EdgeS003G005082F00AtanDown) = N3.frac (1745345973791985717681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082F00AtanDown ^ 2) = (q11EdgeS003G005082F00AtanDown * q11EdgeS003G005082F00AtanDown) := pow_two q11EdgeS003G005082F00AtanDown
  have hBridge10 : (q11EdgeS003G005082F00AtanDown ^ 2) = N3.frac (1745345973791985717681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9279532859756686191220868137539364281683833652440876305188884766380176149728307453121 : Int) * (1745345973791985717681 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (16195995315446763495350871593610701231509895962507433118216345969348252715924558285844396523154456448332401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G005082F00AtanP4 * (q11EdgeS003G005082F00AtanDown ^ 2)) = N3.frac (16195995315446763495350871593610701231509895962507433118216345969348252715924558285844396523154456448332401) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16195995315446763495350871593610701231509895962507433118216345969348252715924558285844396523154456448332401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (16195995315446763495350871593610701231509895962507433118216345969348252715924558285844396523154456448332401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G005082F00AtanP4 * (q11EdgeS003G005082F00AtanDown ^ 2)) = q11EdgeS003G005082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082F00AtanDown ^ 2) 4 q11EdgeS003G005082F00AtanP4 q11EdgeS003G005082F00AtanP5 q11EdgeS003G005082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d16a46a2ac1b2537 : q11EdgeS003G005082F00AtanP6 = N3.frac (28267615215368870335956266929962662070096585016770342860565826066804434789484908331047169087770221342583661975017167901630882081) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G005082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082F00AtanP6_exact : (q11EdgeS003G005082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G005082F00AtanP6 := by
  have hBridge1 : q11EdgeS003G005082F00AtanP6 = N3.frac (28267615215368870335956266929962662070096585016770342860565826066804434789484908331047169087770221342583661975017167901630882081) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_d16a46a2ac1b2537
  have hBridge2 : q11EdgeS003G005082F00AtanP5 = N3.frac (16195995315446763495350871593610701231509895962507433118216345969348252715924558285844396523154456448332401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c9e7063de0253170
  have hBridge3 : q11EdgeS003G005082F00AtanDown = N3.frac (41777338041) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (41777338041 : Int) * (41777338041 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1745345973791985717681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G005082F00AtanDown * q11EdgeS003G005082F00AtanDown) = N3.frac (1745345973791985717681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082F00AtanDown ^ 2) = (q11EdgeS003G005082F00AtanDown * q11EdgeS003G005082F00AtanDown) := pow_two q11EdgeS003G005082F00AtanDown
  have hBridge10 : (q11EdgeS003G005082F00AtanDown ^ 2) = N3.frac (1745345973791985717681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16195995315446763495350871593610701231509895962507433118216345969348252715924558285844396523154456448332401 : Int) * (1745345973791985717681 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (28267615215368870335956266929962662070096585016770342860565826066804434789484908331047169087770221342583661975017167901630882081 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G005082F00AtanP5 * (q11EdgeS003G005082F00AtanDown ^ 2)) = N3.frac (28267615215368870335956266929962662070096585016770342860565826066804434789484908331047169087770221342583661975017167901630882081) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (28267615215368870335956266929962662070096585016770342860565826066804434789484908331047169087770221342583661975017167901630882081 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (28267615215368870335956266929962662070096585016770342860565826066804434789484908331047169087770221342583661975017167901630882081 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G005082F00AtanP5 * (q11EdgeS003G005082F00AtanDown ^ 2)) = q11EdgeS003G005082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082F00AtanDown ^ 2) 5 q11EdgeS003G005082F00AtanP5 q11EdgeS003G005082F00AtanP6 q11EdgeS003G005082F00AtanP5_exact hBridge19
def q11EdgeS003G005082F00AtanSeries : QI := ⟨((159055577952794864640884875910172544557345664638389727694664935257312535334800639754581934431837557922678129028477577640822779662758321950081776702428820391 : Rat) / (5005 * 2 ^ 507)), ((159055577954703043438609447455903516407192949794673977531713377765218956295880451384776397723613355223062442291987177683863233159488446744878030890695642201 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS003G005082F00AtanShifted : QI := ⟨((159055577952794864640884875910172544557345664638389727694664935257312535334800639754581934431837557922678129028477577640822779662758321950081776702428820391 : Rat) / (5005 * 2 ^ 507)), ((159055577954703043438609447455903516407192949794673977531713377765218956295880451384776397723613355223062442291987177683863233159488446744878030890695642201 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS003G005082F00AtanPositive : QI := ⟨((59795500884240698664809152426326705884308152630447388111349616534453454231036491506101879614815893412474281219163189700847889152851234142339898321610273464403493027702219 : Rat) / (95462799072265625 * 2 ^ 507)), ((59795500884277094287219161740691022700406814709174393410754309953143021150263189247428783893922400729723319992189616707363891306692777820895443726129060884695935767943733 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS003G005082F00AtanValue : QI := ⟨((1643714434093 : Rat) / 1099511627776), ((1643714434095 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_05c1f6b6f974481d : q11EdgeS003G005082F00AtanSeries.lo = N3.frac (159055577952794864640884875910172544557345664638389727694664935257312535334800639754581934431837557922678129028477577640822779662758321950081776702428820391) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G005082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_79e592b0630fe5db : q11EdgeS003G005082F00AtanSeries.hi = N3.frac (159055577954703043438609447455903516407192949794673977531713377765218956295880451384776397723613355223062442291987177683863233159488446744878030890695642201) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G005082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082F00AtanSeries_exact : atser q11EdgeS003G005082F00AtanRatio = q11EdgeS003G005082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G005082F00AtanRatio q11EdgeS003G005082F00AtanDown q11EdgeS003G005082F00AtanUp q11EdgeS003G005082F00AtanH0 q11EdgeS003G005082F00AtanP6 q11EdgeS003G005082F00AtanSeries
    q11EdgeS003G005082F00AtanDown_exact q11EdgeS003G005082F00AtanUp_exact q11EdgeS003G005082F00AtanH0_exact q11EdgeS003G005082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G005082F00AtanDown = N3.frac (41777338041) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G005082F00AtanUp = N3.frac (83554676083) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G005082F00AtanH0 = N3.frac (969003009179094434189189109621266209355895086206209763482590976145837236522851378206296584325051264355402190834771548813) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_965b88e84ae87c37
  have hBridge7 : q11EdgeS003G005082F00AtanP6 = N3.frac (28267615215368870335956266929962662070096585016770342860565826066804434789484908331047169087770221342583661975017167901630882081) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_d16a46a2ac1b2537
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (41777338041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41777338041 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G005082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (41777338041 : Int) * (969003009179094434189189109621266209355895086206209763482590976145837236522851378206296584325051264355402190834771548813 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (40482366277221254087383381180323443910711905892567661522366860628980809545180433448527192638051328495630091291016242971769833295333 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G005082F00AtanDown * q11EdgeS003G005082F00AtanH0) = N3.frac (40482366277221254087383381180323443910711905892567661522366860628980809545180433448527192638051328495630091291016242971769833295333) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (41777338041 : Int) * (28267615215368870335956266929962662070096585016770342860565826066804434789484908331047169087770221342583661975017167901630882081 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (1180945716465380314533542200525479404810673869765310267749329444125298320838251687614054718495862135962510514653969920204887995902946543321 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G005082F00AtanDown * q11EdgeS003G005082F00AtanP6) = N3.frac (1180945716465380314533542200525479404810673869765310267749329444125298320838251687614054718495862135962510514653969920204887995902946543321) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1180945716465380314533542200525479404810673869765310267749329444125298320838251687614054718495862135962510514653969920204887995902946543321 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (1180945716465380314533542200525479404810673869765310267749329444125298320838251687614054718495862135962510514653969920204887995902946543321 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G005082F00AtanDown * q11EdgeS003G005082F00AtanP6) / (13 : Rat)) = N3.frac (1180945716465380314533542200525479404810673869765310267749329444125298320838251687614054718495862135962510514653969920204887995902946543321) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((40482366277221254087383381180323443910711905892567661522366860628980809545180433448527192638051328495630091291016242971769833295333 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (1180945716465380314533542200525479404810673869765310267749329444125298320838251687614054718495862135962510514653969920204887995902946543321 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (159055577952794864640884875910172544557345664638389727694664935257312535334800639754581934431837557922678129028477577640822779662758321950081776702428820391 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G005082F00AtanDown * q11EdgeS003G005082F00AtanH0) - ((q11EdgeS003G005082F00AtanDown * q11EdgeS003G005082F00AtanP6) / (13 : Rat))) = N3.frac (159055577952794864640884875910172544557345664638389727694664935257312535334800639754581934431837557922678129028477577640822779662758321950081776702428820391) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((40482366277221254087383381180323443910711905892567661522366860628980809545180433448527192638051328495630091291016242971769833295333 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (1180945716465380314533542200525479404810673869765310267749329444125298320838251687614054718495862135962510514653969920204887995902946543321 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (159055577952795773969086554253014735384840069257531431913544654546218702318472616234288979885637020744811370842322268773919063219596879713838621971267177561 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G005082F00AtanDown * q11EdgeS003G005082F00AtanH0) + ((q11EdgeS003G005082F00AtanDown * q11EdgeS003G005082F00AtanP6) / (13 : Rat))) = N3.frac (159055577952795773969086554253014735384840069257531431913544654546218702318472616234288979885637020744811370842322268773919063219596879713838621971267177561) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((83554676083 : Int) * 549755813888 - (41777338041 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS003G005082F00AtanUp - q11EdgeS003G005082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((159055577952795773969086554253014735384840069257531431913544654546218702318472616234288979885637020744811370842322268773919063219596879713838621971267177561 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (159055577954703043438609447455903516407192949794673977531713377765218956295880451384776397723613355223062442291987177683863233159488446744878030890695642201 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G005082F00AtanDown * q11EdgeS003G005082F00AtanH0) + ((q11EdgeS003G005082F00AtanDown * q11EdgeS003G005082F00AtanP6) / (13 : Rat))) + (q11EdgeS003G005082F00AtanUp - q11EdgeS003G005082F00AtanDown)) = N3.frac (159055577954703043438609447455903516407192949794673977531713377765218956295880451384776397723613355223062442291987177683863233159488446744878030890695642201) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G005082F00AtanSeries.lo = N3.frac (159055577952794864640884875910172544557345664638389727694664935257312535334800639754581934431837557922678129028477577640822779662758321950081776702428820391) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_05c1f6b6f974481d
  have hBridge52 : q11EdgeS003G005082F00AtanSeries.hi = N3.frac (159055577954703043438609447455903516407192949794673977531713377765218956295880451384776397723613355223062442291987177683863233159488446744878030890695642201) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_79e592b0630fe5db
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (159055577952794864640884875910172544557345664638389727694664935257312535334800639754581934431837557922678129028477577640822779662758321950081776702428820391 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (159055577952794864640884875910172544557345664638389727694664935257312535334800639754581934431837557922678129028477577640822779662758321950081776702428820391 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G005082F00AtanDown * q11EdgeS003G005082F00AtanH0) - ((q11EdgeS003G005082F00AtanDown * q11EdgeS003G005082F00AtanP6) / (13 : Rat))) = q11EdgeS003G005082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (159055577954703043438609447455903516407192949794673977531713377765218956295880451384776397723613355223062442291987177683863233159488446744878030890695642201 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (159055577954703043438609447455903516407192949794673977531713377765218956295880451384776397723613355223062442291987177683863233159488446744878030890695642201 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G005082F00AtanDown * q11EdgeS003G005082F00AtanH0) + ((q11EdgeS003G005082F00AtanDown * q11EdgeS003G005082F00AtanP6) / (13 : Rat))) + (q11EdgeS003G005082F00AtanUp - q11EdgeS003G005082F00AtanDown)) = q11EdgeS003G005082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_7023bf9b5300f016 : q11EdgeS003G005082F00AtanShifted.lo = N3.frac (159055577952794864640884875910172544557345664638389727694664935257312535334800639754581934431837557922678129028477577640822779662758321950081776702428820391) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G005082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8dd8d83da76b1660 : q11EdgeS003G005082F00AtanShifted.hi = N3.frac (159055577954703043438609447455903516407192949794673977531713377765218956295880451384776397723613355223062442291987177683863233159488446744878030890695642201) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G005082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082F00AtanShifted_exact : atanS q11EdgeS003G005082F00AtanReduced = q11EdgeS003G005082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G005082F00AtanReduced q11EdgeS003G005082F00AtanRatio q11EdgeS003G005082F00AtanIndex q11EdgeS003G005082F00AtanSeries q11EdgeS003G005082F00AtanShifted
    q11EdgeS003G005082F00AtanIndex_exact q11EdgeS003G005082F00AtanRatio_exact q11EdgeS003G005082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G005082F00AtanSeries.lo = N3.frac (159055577952794864640884875910172544557345664638389727694664935257312535334800639754581934431837557922678129028477577640822779662758321950081776702428820391) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_05c1f6b6f974481d
  have hBridge5 : q11EdgeS003G005082F00AtanSeries.hi = N3.frac (159055577954703043438609447455903516407192949794673977531713377765218956295880451384776397723613355223062442291987177683863233159488446744878030890695642201) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_79e592b0630fe5db
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (159055577952794864640884875910172544557345664638389727694664935257312535334800639754581934431837557922678129028477577640822779662758321950081776702428820391 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (159055577952794864640884875910172544557345664638389727694664935257312535334800639754581934431837557922678129028477577640822779662758321950081776702428820391 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G005082F00AtanSeries.lo) = N3.frac (159055577952794864640884875910172544557345664638389727694664935257312535334800639754581934431837557922678129028477577640822779662758321950081776702428820391) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (159055577954703043438609447455903516407192949794673977531713377765218956295880451384776397723613355223062442291987177683863233159488446744878030890695642201 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (159055577954703043438609447455903516407192949794673977531713377765218956295880451384776397723613355223062442291987177683863233159488446744878030890695642201 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G005082F00AtanSeries.hi) = N3.frac (159055577954703043438609447455903516407192949794673977531713377765218956295880451384776397723613355223062442291987177683863233159488446744878030890695642201) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G005082F00AtanShifted.lo = N3.frac (159055577952794864640884875910172544557345664638389727694664935257312535334800639754581934431837557922678129028477577640822779662758321950081776702428820391) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7023bf9b5300f016
  have hBridge17 : q11EdgeS003G005082F00AtanShifted.hi = N3.frac (159055577954703043438609447455903516407192949794673977531713377765218956295880451384776397723613355223062442291987177683863233159488446744878030890695642201) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8dd8d83da76b1660
  have hInt18 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (159055577952794864640884875910172544557345664638389727694664935257312535334800639754581934431837557922678129028477577640822779662758321950081776702428820391 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (159055577952794864640884875910172544557345664638389727694664935257312535334800639754581934431837557922678129028477577640822779662758321950081776702428820391 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G005082F00AtanSeries.lo) = q11EdgeS003G005082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (159055577954703043438609447455903516407192949794673977531713377765218956295880451384776397723613355223062442291987177683863233159488446744878030890695642201 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (159055577954703043438609447455903516407192949794673977531713377765218956295880451384776397723613355223062442291987177683863233159488446744878030890695642201 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G005082F00AtanSeries.hi) = q11EdgeS003G005082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G005082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_985c550532dd1de1 : q11EdgeS003G005082F00AtanPositive.lo = N3.frac (59795500884240698664809152426326705884308152630447388111349616534453454231036491506101879614815893412474281219163189700847889152851234142339898321610273464403493027702219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G005082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_98cbf3c6ab1be3b5 : q11EdgeS003G005082F00AtanPositive.hi = N3.frac (59795500884277094287219161740691022700406814709174393410754309953143021150263189247428783893922400729723319992189616707363891306692777820895443726129060884695935767943733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G005082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082F00AtanPositive_exact : atanP q11EdgeS003G005082F00AtanMagnitude = q11EdgeS003G005082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G005082F00AtanMagnitude q11EdgeS003G005082F00AtanReduced q11EdgeS003G005082F00AtanShifted q11EdgeS003G005082F00AtanPositive
    q11EdgeS003G005082F00AtanReduced_exact q11EdgeS003G005082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G005082F00AtanMagnitude = N3.frac (6927764728201731809) (526458405000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (526458405000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 526458404999999999 rfl
  have hInt7 : (1 : Int) * 526458405000000000 < (6927764728201731809 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6401306323201731808 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G005082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G005082F00AtanShifted.lo = N3.frac (159055577952794864640884875910172544557345664638389727694664935257312535334800639754581934431837557922678129028477577640822779662758321950081776702428820391) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7023bf9b5300f016
  have hBridge24 : q11EdgeS003G005082F00AtanShifted.hi = N3.frac (159055577954703043438609447455903516407192949794673977531713377765218956295880451384776397723613355223062442291987177683863233159488446744878030890695642201) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8dd8d83da76b1660
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (159055577954703043438609447455903516407192949794673977531713377765218956295880451384776397723613355223062442291987177683863233159488446744878030890695642201 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (59795500884240698664809152426326705884308152630447388111349616534453454231036491506101879614815893412474281219163189700847889152851234142339898321610273464403493027702219 : Int) * 100000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G005082F00AtanShifted.hi) = N3.frac (59795500884240698664809152426326705884308152630447388111349616534453454231036491506101879614815893412474281219163189700847889152851234142339898321610273464403493027702219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (159055577952794864640884875910172544557345664638389727694664935257312535334800639754581934431837557922678129028477577640822779662758321950081776702428820391 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (59795500884277094287219161740691022700406814709174393410754309953143021150263189247428783893922400729723319992189616707363891306692777820895443726129060884695935767943733 : Int) * 200000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G005082F00AtanShifted.lo) = N3.frac (59795500884277094287219161740691022700406814709174393410754309953143021150263189247428783893922400729723319992189616707363891306692777820895443726129060884695935767943733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G005082F00AtanPositive.lo = N3.frac (59795500884240698664809152426326705884308152630447388111349616534453454231036491506101879614815893412474281219163189700847889152851234142339898321610273464403493027702219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_985c550532dd1de1
  have hBridge46 : q11EdgeS003G005082F00AtanPositive.hi = N3.frac (59795500884277094287219161740691022700406814709174393410754309953143021150263189247428783893922400729723319992189616707363891306692777820895443726129060884695935767943733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_98cbf3c6ab1be3b5
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (59795500884240698664809152426326705884308152630447388111349616534453454231036491506101879614815893412474281219163189700847889152851234142339898321610273464403493027702219 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (59795500884240698664809152426326705884308152630447388111349616534453454231036491506101879614815893412474281219163189700847889152851234142339898321610273464403493027702219 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G005082F00AtanShifted.hi) = q11EdgeS003G005082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (59795500884277094287219161740691022700406814709174393410754309953143021150263189247428783893922400729723319992189616707363891306692777820895443726129060884695935767943733 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (59795500884277094287219161740691022700406814709174393410754309953143021150263189247428783893922400729723319992189616707363891306692777820895443726129060884695935767943733 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G005082F00AtanShifted.lo) = q11EdgeS003G005082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G005082F00AtanValue_exact : atanI q11EdgeS003G005082F00AtanArgument = q11EdgeS003G005082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G005082F00AtanArgument q11EdgeS003G005082F00AtanMagnitude q11EdgeS003G005082F00AtanPositive q11EdgeS003G005082F00AtanValue
    q11EdgeS003G005082F00AtanMagnitude_exact q11EdgeS003G005082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G005082F00AtanArgument = N3.frac (6927764728201731809) (526458405000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (526458405000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 526458404999999999 rfl
  have hInt7 : (0 : Int) * 526458405000000000 ≤ (6927764728201731809 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6927764728201731809 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G005082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G005082F00AtanPositive.lo = N3.frac (59795500884240698664809152426326705884308152630447388111349616534453454231036491506101879614815893412474281219163189700847889152851234142339898321610273464403493027702219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_985c550532dd1de1
  have hBridge10 : q11EdgeS003G005082F00AtanPositive.hi = N3.frac (59795500884277094287219161740691022700406814709174393410754309953143021150263189247428783893922400729723319992189616707363891306692777820895443726129060884695935767943733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_98cbf3c6ab1be3b5
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1643714434093 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (59795500884240698664809152426326705884308152630447388111349616534453454231036491506101879614815893412474281219163189700847889152851234142339898321610273464403493027702219 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 638858290208524931317304331538835655138234335308826250570430026900234778123002240057465985287721860406220158562134153484510632028732490700879673011749133473697234944 rfl
  have hInt13 : (59795500884240698664809152426326705884308152630447388111349616534453454231036491506101879614815893412474281219163189700847889152851234142339898321610273464403493027702219 : Int) * 1099511627776 < ((1643714434093 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 39997700967198536737314811681562342406640500048002433535477635862261062780371769935237400571346622206216224282913796643681311312151556209481733887379788250866526302765055 rfl
  have hBridge14 : (rdn q11EdgeS003G005082F00AtanPositive.lo) = N3.frac (1643714434093) 1099511627776 := root129_rdn_cert (1643714434093 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1643714434095 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (59795500884277094287219161740691022700406814709174393410754309953143021150263189247428783893922400729723319992189616707363891306692777820895443726129060884695935767943733 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 19709072751468574716869477247241590252958630230271022122388325166881943115340128098286691198841495408335516742690118556350269059075944446608572075783023354471207927807 rfl
  have hInt17 : (59795500884277094287219161740691022700406814709174393410754309953143021150263189247428783893922400729723319992189616707363891306692777820895443726129060884695935767943733 : Int) * 1099511627776 ≤ (1643714434095 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 39978630752737276687529259508646639652042679652107471339605817967121081072034552809379171346133068432668294986329668659278445553724508997525826194977016976645528792072192 rfl
  have hBridge18 : (rup q11EdgeS003G005082F00AtanPositive.hi) = N3.frac (1643714434095) 1099511627776 := root129_rup_cert (1643714434095 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G005082F00AtanValue.lo = N3.frac (1643714434093) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G005082F00AtanValue.hi = N3.frac (1643714434095) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1643714434093 : Int) * 1099511627776 = (1643714434093 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G005082F00AtanPositive.lo) = q11EdgeS003G005082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1643714434095 : Int) * 1099511627776 = (1643714434095 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G005082F00AtanPositive.hi) = q11EdgeS003G005082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G005082F00 : EV := ⟨⟨((555453516943 : Rat) / 1099511627776), ((555453516947 : Rat) / 1099511627776)⟩, ⟨((583640541509 : Rat) / 549755813888), ((1167281083019 : Rat) / 1099511627776)⟩, ⟨((1643714434093 : Rat) / 1099511627776), ((1643714434095 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G005082F00AtU_exact : edge q11EdgeS003G005082F00U q11EdgeS003G005082Y = q11EdgeS003G005082F00 := by
  refine q11Edge082_exact q11EdgeS003G005082F00U q11EdgeS003G005082Y q11EdgeS003G005082F00LogArgument q11EdgeS003G005082F00AtanArgument q11EdgeS003G005082F00LogValue q11EdgeS003G005082F00AtanValue q11EdgeS003G005082F00
    q11EdgeS003G005082F00LogArgument_exact q11EdgeS003G005082F00AtanArgument_exact q11EdgeS003G005082F00LogValue_exact q11EdgeS003G005082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G005082F00U = N3.frac (145483059292236367989) (50466150063568805000) := rfl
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
  have hInt18 : (0 : Int) * 50466150063568805000 ≤ (145483059292236367989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 145483059292236367989 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G005082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (10093230012713761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10093230012713760 rfl
  have hInt22 : (0 : Int) * 10093230012713761 ≤ (2211125301000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2211125301000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G005082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G005082F00LogValue.lo = N3.frac (583640541509) (274877906944) := rfl
  have hBridge25 : q11EdgeS003G005082F00LogValue.hi = N3.frac (1167281083019) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (583640541509 : Int) * (549755813888 : Int) = (583640541509 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082F00LogValue.lo) = N3.frac (583640541509) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1167281083019 : Int) * (1099511627776 : Int) = (1167281083019 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082F00LogValue.hi) = N3.frac (1167281083019) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G005082F00AtanValue.lo = N3.frac (1643714434093) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G005082F00AtanValue.hi = N3.frac (1643714434095) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((583640541509 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (33884727621 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082F00LogValue.lo) - (1 : Rat)) = N3.frac (33884727621) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (50466150063568805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (27744059401991211330662563840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (145483059292236367989 : Int) * (33884727621 : Int) * (27744059401991211330662563840000 : Int) = (4929653837587222369257588524169 : Int) * 50466150063568805000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS003G005082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082F00LogValue.lo) - (1 : Rat))) = N3.frac (4929653837587222369257588524169) (27744059401991211330662563840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (10093230012713761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (173400371262445070816641024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2211125301000000 : Int) * (1643714434093 : Int) * (173400371262445070816641024 : Int) = (56788415200655145109265625 : Int) * 10093230012713761 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G005082Y * q11EdgeS003G005082F00AtanValue.lo) = N3.frac (56788415200655145109265625) (173400371262445070816641024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (27744059401991211330662563840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (173400371262445070816641024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (27744059401991211330662563840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((4929653837587222369257588524169 : Int) * 173400371262445070816641024 + (56788415200655145109265625 : Int) * 27744059401991211330662563840000) * (27744059401991211330662563840000 : Int) = (14015800269692045586740088524169 : Int) * 27744059401991211330662563840000 * 173400371262445070816641024 := rfl
  have hBridge57 : ((q11EdgeS003G005082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G005082Y * q11EdgeS003G005082F00AtanValue.lo)) = N3.frac (14015800269692045586740088524169) (27744059401991211330662563840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1167281083019 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (67769455243 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082F00LogValue.hi) - (1 : Rat)) = N3.frac (67769455243) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (50466150063568805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1913383407033876643493969920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (145483059292236367989 : Int) * (67769455243 : Int) * (1913383407033876643493969920000 : Int) = (339976126735169924062324600563 : Int) * 50466150063568805000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G005082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082F00LogValue.hi) - (1 : Rat))) = N3.frac (339976126735169924062324600563) (1913383407033876643493969920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (10093230012713761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (173400371262445070816641024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2211125301000000 : Int) * (1643714434095 : Int) * (173400371262445070816641024 : Int) = (56788415200724242774921875 : Int) * 10093230012713761 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G005082Y * q11EdgeS003G005082F00AtanValue.hi) = N3.frac (56788415200724242774921875) (173400371262445070816641024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1913383407033876643493969920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (173400371262445070816641024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (55488118803982422661325127680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((339976126735169924062324600563 : Int) * 173400371262445070816641024 + (56788415200724242774921875 : Int) * 1913383407033876643493969920000) * (55488118803982422661325127680000 : Int) = (28031600539551685485782413416327 : Int) * 1913383407033876643493969920000 * 173400371262445070816641024 := rfl
  have hBridge77 : ((q11EdgeS003G005082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G005082Y * q11EdgeS003G005082F00AtanValue.hi)) = N3.frac (28031600539551685485782413416327) (55488118803982422661325127680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (27744059401991211330662563840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (555453516943 : Int) * 27744059401991211330662563840000 ≤ (14015800269692045586740088524169 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 877090522519755326135566598144 rfl
  have hInt80 : (14015800269692045586740088524169 : Int) * 1099511627776 < ((555453516943 : Int)+1) * 27744059401991211330662563840000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26866968879471456004526997241855 rfl
  have hBridge81 : (rdn ((q11EdgeS003G005082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G005082Y * q11EdgeS003G005082F00AtanValue.lo))) = N3.frac (555453516943) 1099511627776 := root129_rdn_cert (555453516943 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (55488118803982422661325127680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((555453516947 : Int)-1) * 55488118803982422661325127680000 < (28031600539551685485782413416327 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19561719758523453720987279818751 rfl
  have hInt84 : (28031600539551685485782413416327 : Int) * 1099511627776 ≤ (555453516947 : Int) * 55488118803982422661325127680000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35926399045458968940337847861248 rfl
  have hBridge85 : (rup ((q11EdgeS003G005082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G005082Y * q11EdgeS003G005082F00AtanValue.hi))) = N3.frac (555453516947) 1099511627776 := root129_rup_cert (555453516947 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G005082F00.g.lo = N3.frac (555453516943) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (555453516943 : Int) * 1099511627776 = (555453516943 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G005082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G005082Y * q11EdgeS003G005082F00AtanValue.lo))) = q11EdgeS003G005082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G005082F00.g.hi = N3.frac (555453516947) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (555453516947 : Int) * 1099511627776 = (555453516947 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G005082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G005082Y * q11EdgeS003G005082F00AtanValue.hi))) = q11EdgeS003G005082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G005082F00.l.lo = N3.frac (583640541509) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (583640541509 : Int) * 549755813888 = (583640541509 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082F00LogValue.lo) = q11EdgeS003G005082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G005082F00.l.hi = N3.frac (1167281083019) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1167281083019 : Int) * 1099511627776 = (1167281083019 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082F00LogValue.hi) = q11EdgeS003G005082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G005082F00.a.lo = N3.frac (1643714434093) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1643714434093 : Int) * 1099511627776 = (1643714434093 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G005082F00AtanValue.lo = q11EdgeS003G005082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G005082F00.a.hi = N3.frac (1643714434095) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1643714434095 : Int) * 1099511627776 = (1643714434095 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G005082F00AtanValue.hi = q11EdgeS003G005082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G005082F00_exact : edge (q11EdgeS003G005082X + frequencyEdge 0) q11EdgeS003G005082Y = q11EdgeS003G005082F00 := by
  rw [q11EdgeS003G005082F00U_exact]
  exact q11EdgeS003G005082F00AtU_exact

end Li2Lean.P0.Q11Data
end
