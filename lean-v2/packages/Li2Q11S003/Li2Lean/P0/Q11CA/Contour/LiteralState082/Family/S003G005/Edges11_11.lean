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
def q11EdgeS003G005082F02U : Rat := ((246415359419373977989 : Rat) / 50466150063568805000)
def q11EdgeS003G005082F02LogArgument : Rat := ((60842756235197318373734599516318256484121 : Rat) / 2546832302238645700942492969128025000000)
def q11EdgeS003G005082F02AtanArgument : Rat := ((246415359419373977989 : Rat) / 11055626505000000000)
theorem q11EdgeS003G005082F02U_exact : q11EdgeS003G005082X + frequencyEdge 2 = q11EdgeS003G005082F02U := by
  have hBridge1 : q11EdgeS003G005082X = N3.frac (120249984260451965489) (50466150063568805000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (50466150063568805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (50466150063568805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((120249984260451965489 : Int) * 2 + (5 : Int) * 50466150063568805000) * (50466150063568805000 : Int) = (246415359419373977989 : Int) * 50466150063568805000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G005082X + frequencyEdge 2) = N3.frac (246415359419373977989) (50466150063568805000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G005082F02U = N3.frac (246415359419373977989) (50466150063568805000) := rfl
  have hInt9 : (50466150063568805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (50466150063568805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (246415359419373977989 : Int) * 50466150063568805000 = (246415359419373977989 : Int) * 50466150063568805000 := rfl
  have hBridge12 : (q11EdgeS003G005082X + frequencyEdge 2) = q11EdgeS003G005082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G005082F02LogArgument_exact : q11EdgeS003G005082F02U ^ 2 + q11EdgeS003G005082Y ^ 2 = q11EdgeS003G005082F02LogArgument := by
  have hBridge1 : q11EdgeS003G005082F02U = N3.frac (246415359419373977989) (50466150063568805000) := rfl
  have hInt2 : (50466150063568805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (50466150063568805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2546832302238645700942492969128025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (246415359419373977989 : Int) * (246415359419373977989 : Int) * (2546832302238645700942492969128025000000 : Int) = (60720529357779259858709599516318256484121 : Int) * 50466150063568805000 * 50466150063568805000 := rfl
  have hBridge6 : (q11EdgeS003G005082F02U * q11EdgeS003G005082F02U) = N3.frac (60720529357779259858709599516318256484121) (2546832302238645700942492969128025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082F02U ^ 2) = (q11EdgeS003G005082F02U * q11EdgeS003G005082F02U) := pow_two q11EdgeS003G005082F02U
  have hBridge8 : (q11EdgeS003G005082F02U ^ 2) = N3.frac (60720529357779259858709599516318256484121) (2546832302238645700942492969128025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((60720529357779259858709599516318256484121 : Int) * 101873292089545828037699718765121 + (4889075096722340601000000000000 : Int) * 2546832302238645700942492969128025000000) * (2546832302238645700942492969128025000000 : Int) = (60842756235197318373734599516318256484121 : Int) * 2546832302238645700942492969128025000000 * 101873292089545828037699718765121 := rfl
  have hBridge21 : ((q11EdgeS003G005082F02U ^ 2) + (q11EdgeS003G005082Y ^ 2)) = N3.frac (60842756235197318373734599516318256484121) (2546832302238645700942492969128025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G005082F02LogArgument = N3.frac (60842756235197318373734599516318256484121) (2546832302238645700942492969128025000000) := rfl
  have hInt23 : (2546832302238645700942492969128025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2546832302238645700942492969128025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (60842756235197318373734599516318256484121 : Int) * 2546832302238645700942492969128025000000 = (60842756235197318373734599516318256484121 : Int) * 2546832302238645700942492969128025000000 := rfl
  have hBridge26 : ((q11EdgeS003G005082F02U ^ 2) + (q11EdgeS003G005082Y ^ 2)) = q11EdgeS003G005082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G005082F02AtanArgument_exact : q11EdgeS003G005082F02U / q11EdgeS003G005082Y = q11EdgeS003G005082F02AtanArgument := by
  have hBridge1 : q11EdgeS003G005082F02U = N3.frac (246415359419373977989) (50466150063568805000) := rfl
  have hBridge2 : q11EdgeS003G005082Y = N3.frac (2211125301000000) (10093230012713761) := rfl
  have hInt3 : (50466150063568805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (10093230012713761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11055626505000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2211125301000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (246415359419373977989 : Int) * 10093230012713761 * (11055626505000000000 : Int) = (246415359419373977989 : Int) * 50466150063568805000 * (2211125301000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G005082F02U / q11EdgeS003G005082Y) = N3.frac (246415359419373977989) (11055626505000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G005082F02AtanArgument = N3.frac (246415359419373977989) (11055626505000000000) := rfl
  have hInt10 : (11055626505000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (11055626505000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (246415359419373977989 : Int) * 11055626505000000000 = (246415359419373977989 : Int) * 11055626505000000000 := rfl
  have hBridge13 : (q11EdgeS003G005082F02U / q11EdgeS003G005082Y) = q11EdgeS003G005082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G005082F02LogK : Int := 5
def q11EdgeS003G005082F02LogDown : Rat := ((820839748259 : Rat) / 1099511627776)
def q11EdgeS003G005082F02LogUp : Rat := ((205209937065 : Rat) / 274877906944)
def q11EdgeS003G005082F02LogY : Rat := ((-278671879517 : Rat) / 1920351376035)
theorem q11EdgeS003G005082F02LogK_exact : logRed q11EdgeS003G005082F02LogArgument = q11EdgeS003G005082F02LogK := by
  have hBridge1 : q11EdgeS003G005082F02LogArgument = N3.frac (60842756235197318373734599516318256484121) (2546832302238645700942492969128025000000) := rfl
  have hInt2 : (2546832302238645700942492969128025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-642676199478166296368901168281728677719 : Int) * 60842756235197318373734599516318256484121 + (15353265037765775636291305351309992407490 : Int) * 2546832302238645700942492969128025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G005082F02LogArgument.num = (60842756235197318373734599516318256484121 : Int) ∧ q11EdgeS003G005082F02LogArgument.den = (2546832302238645700942492969128025000000 : Nat) := N3.canonical hInt2 (-642676199478166296368901168281728677719) (15353265037765775636291305351309992407490) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 135 ≤ 60842756235197318373734599516318256484121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (60842756235197318373734599516318256484121 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 60842756235197318373734599516318256484121 = 135 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 130 ≤ 2546832302238645700942492969128025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (2546832302238645700942492969128025000000 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 2546832302238645700942492969128025000000 = 130 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (2546832302238645700942492969128025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (81498633671636662430159775012096800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (60842756235197318373734599516318256484121 : Int) * 1 * (81498633671636662430159775012096800000000 : Int) = (60842756235197318373734599516318256484121 : Int) * 2546832302238645700942492969128025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS003G005082F02LogArgument / pow2z (5 : Int)) = N3.frac (60842756235197318373734599516318256484121) (81498633671636662430159775012096800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (81498633671636662430159775012096800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 81498633671636662430159775012096799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (60842756235197318373734599516318256484121 : Int) * 3 ≤ (4 : Int) * 81498633671636662430159775012096800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 143466265980954694599435301499432430547637 rfl
  have hBridge42 : (q11EdgeS003G005082F02LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (81498633671636662430159775012096800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 81498633671636662430159775012096799999999 rfl
  have hInt45 : (2 : Int) * 81498633671636662430159775012096800000000 ≤ (60842756235197318373734599516318256484121 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19531001362318630260884248524761169452363 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G005082F02LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (135 : Int) - 130 = 5 := rfl
  have he : (Nat.log2 q11EdgeS003G005082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G005082F02LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 60842756235197318373734599516318256484121 : Int) - (Nat.log2 2546832302238645700942492969128025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G005082F02LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS003G005082F02LogDown_exact : rdn (q11EdgeS003G005082F02LogArgument / pow2z q11EdgeS003G005082F02LogK) = q11EdgeS003G005082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G005082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G005082F02LogK]
  have hBridge8 : pow2z q11EdgeS003G005082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082F02LogArgument = N3.frac (60842756235197318373734599516318256484121) (2546832302238645700942492969128025000000) := rfl
  have hInt10 : (2546832302238645700942492969128025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (81498633671636662430159775012096800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (60842756235197318373734599516318256484121 : Int) * 1 * (81498633671636662430159775012096800000000 : Int) = (60842756235197318373734599516318256484121 : Int) * 2546832302238645700942492969128025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G005082F02LogArgument / pow2z q11EdgeS003G005082F02LogK) = N3.frac (60842756235197318373734599516318256484121) (81498633671636662430159775012096800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (81498633671636662430159775012096800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (820839748259 : Int) * 81498633671636662430159775012096800000000 ≤ (60842756235197318373734599516318256484121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 61478171967729748320932469582676206544896 rfl
  have hInt18 : (60842756235197318373734599516318256484121 : Int) * 1099511627776 < ((820839748259 : Int)+1) * 81498633671636662430159775012096800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20020461703906914109227305429420593455103 rfl
  have hBridge19 : (rdn (q11EdgeS003G005082F02LogArgument / pow2z q11EdgeS003G005082F02LogK)) = N3.frac (820839748259) 1099511627776 := root129_rdn_cert (820839748259 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G005082F02LogDown = N3.frac (820839748259) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (820839748259 : Int) * 1099511627776 = (820839748259 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G005082F02LogArgument / pow2z q11EdgeS003G005082F02LogK)) = q11EdgeS003G005082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G005082F02LogUp_exact : rup (q11EdgeS003G005082F02LogArgument / pow2z q11EdgeS003G005082F02LogK) = q11EdgeS003G005082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G005082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G005082F02LogK]
  have hBridge8 : pow2z q11EdgeS003G005082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082F02LogArgument = N3.frac (60842756235197318373734599516318256484121) (2546832302238645700942492969128025000000) := rfl
  have hInt10 : (2546832302238645700942492969128025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (81498633671636662430159775012096800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (60842756235197318373734599516318256484121 : Int) * 1 * (81498633671636662430159775012096800000000 : Int) = (60842756235197318373734599516318256484121 : Int) * 2546832302238645700942492969128025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G005082F02LogArgument / pow2z q11EdgeS003G005082F02LogK) = N3.frac (60842756235197318373734599516318256484121) (81498633671636662430159775012096800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (81498633671636662430159775012096800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((820839748260 : Int)-1) * 81498633671636662430159775012096800000000 < (60842756235197318373734599516318256484121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 61478171967729748320932469582676206544895 rfl
  have hInt18 : (60842756235197318373734599516318256484121 : Int) * 1099511627776 ≤ (820839748260 : Int) * 81498633671636662430159775012096800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20020461703906914109227305429420593455104 rfl
  have hBridge19 : (rup (q11EdgeS003G005082F02LogArgument / pow2z q11EdgeS003G005082F02LogK)) = N3.frac (820839748260) 1099511627776 := root129_rup_cert (820839748260 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G005082F02LogUp = N3.frac (205209937065) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (820839748260 : Int) * 274877906944 = (205209937065 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G005082F02LogArgument / pow2z q11EdgeS003G005082F02LogK)) = q11EdgeS003G005082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G005082F02LogY_exact : logCoordinate q11EdgeS003G005082F02LogDown = q11EdgeS003G005082F02LogY := by
  have hBridge1 : q11EdgeS003G005082F02LogDown = N3.frac (820839748259) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((820839748259 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-278671879517 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G005082F02LogDown - (1 : Rat)) = N3.frac (-278671879517) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((820839748259 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1920351376035 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G005082F02LogDown + (1 : Rat)) = N3.frac (1920351376035) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1920351376035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1920351376035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-278671879517 : Int) * 1099511627776 * (1920351376035 : Int) = (-278671879517 : Int) * 1099511627776 * (1920351376035 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G005082F02LogDown - (1 : Rat)) / (q11EdgeS003G005082F02LogDown + (1 : Rat))) = N3.frac (-278671879517) (1920351376035) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G005082F02LogDown = ((q11EdgeS003G005082F02LogDown - (1 : Rat)) / (q11EdgeS003G005082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G005082F02LogDown = N3.frac (-278671879517) (1920351376035) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G005082F02LogY = N3.frac (-278671879517) (1920351376035) := rfl
  have hInt23 : (1920351376035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1920351376035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-278671879517 : Int) * 1920351376035 = (-278671879517 : Int) * 1920351376035 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G005082F02LogDown = q11EdgeS003G005082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G005082F02LogH0 : Rat := ((52890105099598588402064356334039456134919960937728954409066569149737703034987803619773445034298849112940837350436263548355068 : Rat) / 52516737029018776546502392395100099230238500631943383884291861025194727003890140314580285649050158979811928706464083720703125)
def q11EdgeS003G005082F02LogH1 : Rat := ((4807849694427287091583204131484425096078883401617788435660561208342272799736833075426163666369722287 : Rat) / 14240863797055628125633581500275263180181741752442701360259926924775242946597329343011293104405078125)
def q11EdgeS003G005082F02LogH2 : Rat := ((784144357599716494549922626138263338395092925969992447844609262440916989408 : Rat) / 3861667977853017832843710329723639209780757121774436345346620216915246453125)
def q11EdgeS003G005082F02LogH3 : Rat := ((152086836253679232152255750935128908100073635567847 : Rat) / 1047161168289429726824064301414079355101523083548125)
def q11EdgeS003G005082F02LogH4 : Rat := ((4584907292192948219212564 : Rat) / 40565243481834697695533475)
def q11EdgeS003G005082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G005082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G005082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G005082F02LogP1 : Rat := ((77658016433537364153289 : Rat) / 3687749407439517972321225)
def q11EdgeS003G005082F02LogP2 : Rat := ((6030767516391559311982533346229514003889517521 : Rat) / 13599495692070515932780055862520511105214585500625)
def q11EdgeS003G005082F02LogP3 : Rat := ((468337442894779028192562304108731994527209608235621481428374895276569 : Rat) / 50151532179909322504463770515891418308841001581486186303202859959938265625)
def q11EdgeS003G005082F02LogP4 : Rat := ((36370156836763616614736462022455703152381677516027923313733902068448907995757934546165985441 : Rat) / 184946283078644521112124435068509911430931711070684433250128921100977181124640640818328481875390625)
def q11EdgeS003G005082F02LogP5 : Rat := ((2824434237319720256137291613133364681856798629056791797866968975158783629345540868442993619024020719200755266265449 : Rat) / 682035545831412682422108992144157132860240267947316673821972221106425026024547276812730982455196869867687385798234853515625)
def q11EdgeS003G005082F02LogP6 : Rat := ((219339960417220407238530535157045470997646176352565844184663969937937531691604425636133510571860157439276003829979235660589457747000411761 : Rat) / 2515176179992480321729234183751924056321377097685812408132162389347087291821478337842881150907269005107265544382985285358247623484317561133056640625)
theorem q11EdgeS003G005082F02LogH6_exact : hsum (q11EdgeS003G005082F02LogY ^ 2) 6 0 = q11EdgeS003G005082F02LogH6 := by
  have hBridge1 : q11EdgeS003G005082F02LogY = N3.frac (-278671879517) (1920351376035) := rfl
  have hInt2 : (1920351376035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1920351376035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3687749407439517972321225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-278671879517 : Int) * (-278671879517 : Int) * (3687749407439517972321225 : Int) = (77658016433537364153289 : Int) * 1920351376035 * 1920351376035 := rfl
  have hBridge6 : (q11EdgeS003G005082F02LogY * q11EdgeS003G005082F02LogY) = N3.frac (77658016433537364153289) (3687749407439517972321225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082F02LogY ^ 2) = (q11EdgeS003G005082F02LogY * q11EdgeS003G005082F02LogY) := pow_two q11EdgeS003G005082F02LogY
  have hBridge8 : (q11EdgeS003G005082F02LogY ^ 2) = N3.frac (77658016433537364153289) (3687749407439517972321225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G005082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G005082F02LogH5_exact : hsum (q11EdgeS003G005082F02LogY ^ 2) 5 1 = q11EdgeS003G005082F02LogH5 := by
  have hBridge1 : q11EdgeS003G005082F02LogY = N3.frac (-278671879517) (1920351376035) := rfl
  have hInt2 : (1920351376035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1920351376035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3687749407439517972321225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-278671879517 : Int) * (-278671879517 : Int) * (3687749407439517972321225 : Int) = (77658016433537364153289 : Int) * 1920351376035 * 1920351376035 := rfl
  have hBridge6 : (q11EdgeS003G005082F02LogY * q11EdgeS003G005082F02LogY) = N3.frac (77658016433537364153289) (3687749407439517972321225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082F02LogY ^ 2) = (q11EdgeS003G005082F02LogY * q11EdgeS003G005082F02LogY) := pow_two q11EdgeS003G005082F02LogY
  have hBridge8 : (q11EdgeS003G005082F02LogY ^ 2) = N3.frac (77658016433537364153289) (3687749407439517972321225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G005082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3687749407439517972321225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (77658016433537364153289 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3687749407439517972321225 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G005082F02LogY ^ 2) * q11EdgeS003G005082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G005082F02LogY ^ 2) * q11EdgeS003G005082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G005082F02LogY ^ 2) * q11EdgeS003G005082F02LogH6)) = q11EdgeS003G005082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G005082F02LogY ^ 2) 5 0 q11EdgeS003G005082F02LogH6 q11EdgeS003G005082F02LogH5 q11EdgeS003G005082F02LogH6_exact hBridge32
theorem q11EdgeS003G005082F02LogH4_exact : hsum (q11EdgeS003G005082F02LogY ^ 2) 4 2 = q11EdgeS003G005082F02LogH4 := by
  have hBridge1 : q11EdgeS003G005082F02LogY = N3.frac (-278671879517) (1920351376035) := rfl
  have hInt2 : (1920351376035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1920351376035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3687749407439517972321225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-278671879517 : Int) * (-278671879517 : Int) * (3687749407439517972321225 : Int) = (77658016433537364153289 : Int) * 1920351376035 * 1920351376035 := rfl
  have hBridge6 : (q11EdgeS003G005082F02LogY * q11EdgeS003G005082F02LogY) = N3.frac (77658016433537364153289) (3687749407439517972321225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082F02LogY ^ 2) = (q11EdgeS003G005082F02LogY * q11EdgeS003G005082F02LogY) := pow_two q11EdgeS003G005082F02LogY
  have hBridge8 : (q11EdgeS003G005082F02LogY ^ 2) = N3.frac (77658016433537364153289) (3687749407439517972321225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082F02LogH4 = N3.frac (4584907292192948219212564) (40565243481834697695533475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G005082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3687749407439517972321225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40565243481834697695533475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (77658016433537364153289 : Int) * (1 : Int) * (40565243481834697695533475 : Int) = (77658016433537364153289 : Int) * 3687749407439517972321225 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G005082F02LogY ^ 2) * q11EdgeS003G005082F02LogH5) = N3.frac (77658016433537364153289) (40565243481834697695533475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40565243481834697695533475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (40565243481834697695533475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40565243481834697695533475 + (77658016433537364153289 : Int) * 9) * (40565243481834697695533475 : Int) = (4584907292192948219212564 : Int) * 9 * 40565243481834697695533475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G005082F02LogY ^ 2) * q11EdgeS003G005082F02LogH5)) = N3.frac (4584907292192948219212564) (40565243481834697695533475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (40565243481834697695533475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (40565243481834697695533475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4584907292192948219212564 : Int) * 40565243481834697695533475 = (4584907292192948219212564 : Int) * 40565243481834697695533475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G005082F02LogY ^ 2) * q11EdgeS003G005082F02LogH5)) = q11EdgeS003G005082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G005082F02LogY ^ 2) 4 1 q11EdgeS003G005082F02LogH5 q11EdgeS003G005082F02LogH4 q11EdgeS003G005082F02LogH5_exact hBridge32
theorem q11EdgeS003G005082F02LogH3_exact : hsum (q11EdgeS003G005082F02LogY ^ 2) 3 3 = q11EdgeS003G005082F02LogH3 := by
  have hBridge1 : q11EdgeS003G005082F02LogY = N3.frac (-278671879517) (1920351376035) := rfl
  have hInt2 : (1920351376035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1920351376035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3687749407439517972321225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-278671879517 : Int) * (-278671879517 : Int) * (3687749407439517972321225 : Int) = (77658016433537364153289 : Int) * 1920351376035 * 1920351376035 := rfl
  have hBridge6 : (q11EdgeS003G005082F02LogY * q11EdgeS003G005082F02LogY) = N3.frac (77658016433537364153289) (3687749407439517972321225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082F02LogY ^ 2) = (q11EdgeS003G005082F02LogY * q11EdgeS003G005082F02LogY) := pow_two q11EdgeS003G005082F02LogY
  have hBridge8 : (q11EdgeS003G005082F02LogY ^ 2) = N3.frac (77658016433537364153289) (3687749407439517972321225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082F02LogH3 = N3.frac (152086836253679232152255750935128908100073635567847) (1047161168289429726824064301414079355101523083548125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G005082F02LogH4 = N3.frac (4584907292192948219212564) (40565243481834697695533475) := rfl
  have hInt19 : (3687749407439517972321225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (40565243481834697695533475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (149594452612775675260580614487725622157360440506875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (77658016433537364153289 : Int) * (4584907292192948219212564 : Int) * (149594452612775675260580614487725622157360440506875 : Int) = (356054805843365270239305206771897991816170722996 : Int) * 3687749407439517972321225 * 40565243481834697695533475 := rfl
  have hBridge23 : ((q11EdgeS003G005082F02LogY ^ 2) * q11EdgeS003G005082F02LogH4) = N3.frac (356054805843365270239305206771897991816170722996) (149594452612775675260580614487725622157360440506875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (149594452612775675260580614487725622157360440506875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1047161168289429726824064301414079355101523083548125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 149594452612775675260580614487725622157360440506875 + (356054805843365270239305206771897991816170722996 : Int) * 7) * (1047161168289429726824064301414079355101523083548125 : Int) = (152086836253679232152255750935128908100073635567847 : Int) * 7 * 149594452612775675260580614487725622157360440506875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G005082F02LogY ^ 2) * q11EdgeS003G005082F02LogH4)) = N3.frac (152086836253679232152255750935128908100073635567847) (1047161168289429726824064301414079355101523083548125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1047161168289429726824064301414079355101523083548125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1047161168289429726824064301414079355101523083548125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (152086836253679232152255750935128908100073635567847 : Int) * 1047161168289429726824064301414079355101523083548125 = (152086836253679232152255750935128908100073635567847 : Int) * 1047161168289429726824064301414079355101523083548125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G005082F02LogY ^ 2) * q11EdgeS003G005082F02LogH4)) = q11EdgeS003G005082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G005082F02LogY ^ 2) 3 2 q11EdgeS003G005082F02LogH4 q11EdgeS003G005082F02LogH3 q11EdgeS003G005082F02LogH4_exact hBridge32
theorem q11EdgeS003G005082F02LogH2_exact : hsum (q11EdgeS003G005082F02LogY ^ 2) 2 4 = q11EdgeS003G005082F02LogH2 := by
  have hBridge1 : q11EdgeS003G005082F02LogY = N3.frac (-278671879517) (1920351376035) := rfl
  have hInt2 : (1920351376035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1920351376035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3687749407439517972321225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-278671879517 : Int) * (-278671879517 : Int) * (3687749407439517972321225 : Int) = (77658016433537364153289 : Int) * 1920351376035 * 1920351376035 := rfl
  have hBridge6 : (q11EdgeS003G005082F02LogY * q11EdgeS003G005082F02LogY) = N3.frac (77658016433537364153289) (3687749407439517972321225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082F02LogY ^ 2) = (q11EdgeS003G005082F02LogY * q11EdgeS003G005082F02LogY) := pow_two q11EdgeS003G005082F02LogY
  have hBridge8 : (q11EdgeS003G005082F02LogY ^ 2) = N3.frac (77658016433537364153289) (3687749407439517972321225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082F02LogH2 = N3.frac (784144357599716494549922626138263338395092925969992447844609262440916989408) (3861667977853017832843710329723639209780757121774436345346620216915246453125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G005082F02LogH3 = N3.frac (152086836253679232152255750935128908100073635567847) (1047161168289429726824064301414079355101523083548125) := rfl
  have hInt19 : (3687749407439517972321225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1047161168289429726824064301414079355101523083548125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3861667977853017832843710329723639209780757121774436345346620216915246453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (77658016433537364153289 : Int) * (152086836253679232152255750935128908100073635567847 : Int) * (3861667977853017832843710329723639209780757121774436345346620216915246453125 : Int) = (11810762029112927981180560193535496438941501615105178775285219057867698783 : Int) * 3687749407439517972321225 * 1047161168289429726824064301414079355101523083548125 := rfl
  have hBridge23 : ((q11EdgeS003G005082F02LogY ^ 2) * q11EdgeS003G005082F02LogH3) = N3.frac (11810762029112927981180560193535496438941501615105178775285219057867698783) (3861667977853017832843710329723639209780757121774436345346620216915246453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3861667977853017832843710329723639209780757121774436345346620216915246453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3861667977853017832843710329723639209780757121774436345346620216915246453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3861667977853017832843710329723639209780757121774436345346620216915246453125 + (11810762029112927981180560193535496438941501615105178775285219057867698783 : Int) * 5) * (3861667977853017832843710329723639209780757121774436345346620216915246453125 : Int) = (784144357599716494549922626138263338395092925969992447844609262440916989408 : Int) * 5 * 3861667977853017832843710329723639209780757121774436345346620216915246453125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G005082F02LogY ^ 2) * q11EdgeS003G005082F02LogH3)) = N3.frac (784144357599716494549922626138263338395092925969992447844609262440916989408) (3861667977853017832843710329723639209780757121774436345346620216915246453125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3861667977853017832843710329723639209780757121774436345346620216915246453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3861667977853017832843710329723639209780757121774436345346620216915246453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (784144357599716494549922626138263338395092925969992447844609262440916989408 : Int) * 3861667977853017832843710329723639209780757121774436345346620216915246453125 = (784144357599716494549922626138263338395092925969992447844609262440916989408 : Int) * 3861667977853017832843710329723639209780757121774436345346620216915246453125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G005082F02LogY ^ 2) * q11EdgeS003G005082F02LogH3)) = q11EdgeS003G005082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G005082F02LogY ^ 2) 2 3 q11EdgeS003G005082F02LogH3 q11EdgeS003G005082F02LogH2 q11EdgeS003G005082F02LogH3_exact hBridge32
theorem q11EdgeS003G005082F02LogH1_exact : hsum (q11EdgeS003G005082F02LogY ^ 2) 1 5 = q11EdgeS003G005082F02LogH1 := by
  have hBridge1 : q11EdgeS003G005082F02LogY = N3.frac (-278671879517) (1920351376035) := rfl
  have hInt2 : (1920351376035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1920351376035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3687749407439517972321225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-278671879517 : Int) * (-278671879517 : Int) * (3687749407439517972321225 : Int) = (77658016433537364153289 : Int) * 1920351376035 * 1920351376035 := rfl
  have hBridge6 : (q11EdgeS003G005082F02LogY * q11EdgeS003G005082F02LogY) = N3.frac (77658016433537364153289) (3687749407439517972321225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082F02LogY ^ 2) = (q11EdgeS003G005082F02LogY * q11EdgeS003G005082F02LogY) := pow_two q11EdgeS003G005082F02LogY
  have hBridge8 : (q11EdgeS003G005082F02LogY ^ 2) = N3.frac (77658016433537364153289) (3687749407439517972321225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082F02LogH1 = N3.frac (4807849694427287091583204131484425096078883401617788435660561208342272799736833075426163666369722287) (14240863797055628125633581500275263180181741752442701360259926924775242946597329343011293104405078125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G005082F02LogH2 = N3.frac (784144357599716494549922626138263338395092925969992447844609262440916989408) (3861667977853017832843710329723639209780757121774436345346620216915246453125) := rfl
  have hInt19 : (3687749407439517972321225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3861667977853017832843710329723639209780757121774436345346620216915246453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14240863797055628125633581500275263180181741752442701360259926924775242946597329343011293104405078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (77658016433537364153289 : Int) * (784144357599716494549922626138263338395092925969992447844609262440916989408 : Int) * (14240863797055628125633581500275263180181741752442701360259926924775242946597329343011293104405078125 : Int) = (60895095408744383038676964726004036018302817470221315573918900083858484204389961089065964901362912 : Int) * 3687749407439517972321225 * 3861667977853017832843710329723639209780757121774436345346620216915246453125 := rfl
  have hBridge23 : ((q11EdgeS003G005082F02LogY ^ 2) * q11EdgeS003G005082F02LogH2) = N3.frac (60895095408744383038676964726004036018302817470221315573918900083858484204389961089065964901362912) (14240863797055628125633581500275263180181741752442701360259926924775242946597329343011293104405078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14240863797055628125633581500275263180181741752442701360259926924775242946597329343011293104405078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14240863797055628125633581500275263180181741752442701360259926924775242946597329343011293104405078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14240863797055628125633581500275263180181741752442701360259926924775242946597329343011293104405078125 + (60895095408744383038676964726004036018302817470221315573918900083858484204389961089065964901362912 : Int) * 3) * (14240863797055628125633581500275263180181741752442701360259926924775242946597329343011293104405078125 : Int) = (4807849694427287091583204131484425096078883401617788435660561208342272799736833075426163666369722287 : Int) * 3 * 14240863797055628125633581500275263180181741752442701360259926924775242946597329343011293104405078125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G005082F02LogY ^ 2) * q11EdgeS003G005082F02LogH2)) = N3.frac (4807849694427287091583204131484425096078883401617788435660561208342272799736833075426163666369722287) (14240863797055628125633581500275263180181741752442701360259926924775242946597329343011293104405078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14240863797055628125633581500275263180181741752442701360259926924775242946597329343011293104405078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14240863797055628125633581500275263180181741752442701360259926924775242946597329343011293104405078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4807849694427287091583204131484425096078883401617788435660561208342272799736833075426163666369722287 : Int) * 14240863797055628125633581500275263180181741752442701360259926924775242946597329343011293104405078125 = (4807849694427287091583204131484425096078883401617788435660561208342272799736833075426163666369722287 : Int) * 14240863797055628125633581500275263180181741752442701360259926924775242946597329343011293104405078125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G005082F02LogY ^ 2) * q11EdgeS003G005082F02LogH2)) = q11EdgeS003G005082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G005082F02LogY ^ 2) 1 4 q11EdgeS003G005082F02LogH2 q11EdgeS003G005082F02LogH1 q11EdgeS003G005082F02LogH2_exact hBridge32
theorem q11EdgeS003G005082F02LogH0_exact : hsum (q11EdgeS003G005082F02LogY ^ 2) 0 6 = q11EdgeS003G005082F02LogH0 := by
  have hBridge1 : q11EdgeS003G005082F02LogY = N3.frac (-278671879517) (1920351376035) := rfl
  have hInt2 : (1920351376035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1920351376035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3687749407439517972321225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-278671879517 : Int) * (-278671879517 : Int) * (3687749407439517972321225 : Int) = (77658016433537364153289 : Int) * 1920351376035 * 1920351376035 := rfl
  have hBridge6 : (q11EdgeS003G005082F02LogY * q11EdgeS003G005082F02LogY) = N3.frac (77658016433537364153289) (3687749407439517972321225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082F02LogY ^ 2) = (q11EdgeS003G005082F02LogY * q11EdgeS003G005082F02LogY) := pow_two q11EdgeS003G005082F02LogY
  have hBridge8 : (q11EdgeS003G005082F02LogY ^ 2) = N3.frac (77658016433537364153289) (3687749407439517972321225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082F02LogH0 = N3.frac (52890105099598588402064356334039456134919960937728954409066569149737703034987803619773445034298849112940837350436263548355068) (52516737029018776546502392395100099230238500631943383884291861025194727003890140314580285649050158979811928706464083720703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G005082F02LogH1 = N3.frac (4807849694427287091583204131484425096078883401617788435660561208342272799736833075426163666369722287) (14240863797055628125633581500275263180181741752442701360259926924775242946597329343011293104405078125) := rfl
  have hInt19 : (3687749407439517972321225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14240863797055628125633581500275263180181741752442701360259926924775242946597329343011293104405078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (52516737029018776546502392395100099230238500631943383884291861025194727003890140314580285649050158979811928706464083720703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (77658016433537364153289 : Int) * (4807849694427287091583204131484425096078883401617788435660561208342272799736833075426163666369722287 : Int) * (52516737029018776546502392395100099230238500631943383884291861025194727003890140314580285649050158979811928706464083720703125 : Int) = (373368070579811855561963938939356904681460305785570524774708124542976031097663305193159385248690133128908643972179827651943 : Int) * 3687749407439517972321225 * 14240863797055628125633581500275263180181741752442701360259926924775242946597329343011293104405078125 := rfl
  have hBridge23 : ((q11EdgeS003G005082F02LogY ^ 2) * q11EdgeS003G005082F02LogH1) = N3.frac (373368070579811855561963938939356904681460305785570524774708124542976031097663305193159385248690133128908643972179827651943) (52516737029018776546502392395100099230238500631943383884291861025194727003890140314580285649050158979811928706464083720703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52516737029018776546502392395100099230238500631943383884291861025194727003890140314580285649050158979811928706464083720703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (52516737029018776546502392395100099230238500631943383884291861025194727003890140314580285649050158979811928706464083720703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 52516737029018776546502392395100099230238500631943383884291861025194727003890140314580285649050158979811928706464083720703125 + (373368070579811855561963938939356904681460305785570524774708124542976031097663305193159385248690133128908643972179827651943 : Int) * 1) * (52516737029018776546502392395100099230238500631943383884291861025194727003890140314580285649050158979811928706464083720703125 : Int) = (52890105099598588402064356334039456134919960937728954409066569149737703034987803619773445034298849112940837350436263548355068 : Int) * 1 * 52516737029018776546502392395100099230238500631943383884291861025194727003890140314580285649050158979811928706464083720703125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G005082F02LogY ^ 2) * q11EdgeS003G005082F02LogH1)) = N3.frac (52890105099598588402064356334039456134919960937728954409066569149737703034987803619773445034298849112940837350436263548355068) (52516737029018776546502392395100099230238500631943383884291861025194727003890140314580285649050158979811928706464083720703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (52516737029018776546502392395100099230238500631943383884291861025194727003890140314580285649050158979811928706464083720703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (52516737029018776546502392395100099230238500631943383884291861025194727003890140314580285649050158979811928706464083720703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (52890105099598588402064356334039456134919960937728954409066569149737703034987803619773445034298849112940837350436263548355068 : Int) * 52516737029018776546502392395100099230238500631943383884291861025194727003890140314580285649050158979811928706464083720703125 = (52890105099598588402064356334039456134919960937728954409066569149737703034987803619773445034298849112940837350436263548355068 : Int) * 52516737029018776546502392395100099230238500631943383884291861025194727003890140314580285649050158979811928706464083720703125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G005082F02LogY ^ 2) * q11EdgeS003G005082F02LogH1)) = q11EdgeS003G005082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G005082F02LogY ^ 2) 0 5 q11EdgeS003G005082F02LogH1 q11EdgeS003G005082F02LogH0 q11EdgeS003G005082F02LogH1_exact hBridge32
theorem q11EdgeS003G005082F02LogP0_exact : (q11EdgeS003G005082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G005082F02LogP0 := by
  have hBridge1 : q11EdgeS003G005082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G005082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G005082F02LogP1_exact : (q11EdgeS003G005082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G005082F02LogP1 := by
  have hBridge1 : q11EdgeS003G005082F02LogP1 = N3.frac (77658016433537364153289) (3687749407439517972321225) := rfl
  have hBridge2 : q11EdgeS003G005082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G005082F02LogY = N3.frac (-278671879517) (1920351376035) := rfl
  have hInt4 : (1920351376035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1920351376035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3687749407439517972321225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-278671879517 : Int) * (-278671879517 : Int) * (3687749407439517972321225 : Int) = (77658016433537364153289 : Int) * 1920351376035 * 1920351376035 := rfl
  have hBridge8 : (q11EdgeS003G005082F02LogY * q11EdgeS003G005082F02LogY) = N3.frac (77658016433537364153289) (3687749407439517972321225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082F02LogY ^ 2) = (q11EdgeS003G005082F02LogY * q11EdgeS003G005082F02LogY) := pow_two q11EdgeS003G005082F02LogY
  have hBridge10 : (q11EdgeS003G005082F02LogY ^ 2) = N3.frac (77658016433537364153289) (3687749407439517972321225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3687749407439517972321225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3687749407439517972321225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (77658016433537364153289 : Int) * (3687749407439517972321225 : Int) = (77658016433537364153289 : Int) * 1 * 3687749407439517972321225 := rfl
  have hBridge15 : (q11EdgeS003G005082F02LogP0 * (q11EdgeS003G005082F02LogY ^ 2)) = N3.frac (77658016433537364153289) (3687749407439517972321225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3687749407439517972321225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3687749407439517972321225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (77658016433537364153289 : Int) * 3687749407439517972321225 = (77658016433537364153289 : Int) * 3687749407439517972321225 := rfl
  have hBridge19 : (q11EdgeS003G005082F02LogP0 * (q11EdgeS003G005082F02LogY ^ 2)) = q11EdgeS003G005082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082F02LogY ^ 2) 0 q11EdgeS003G005082F02LogP0 q11EdgeS003G005082F02LogP1 q11EdgeS003G005082F02LogP0_exact hBridge19
theorem q11EdgeS003G005082F02LogP2_exact : (q11EdgeS003G005082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G005082F02LogP2 := by
  have hBridge1 : q11EdgeS003G005082F02LogP2 = N3.frac (6030767516391559311982533346229514003889517521) (13599495692070515932780055862520511105214585500625) := rfl
  have hBridge2 : q11EdgeS003G005082F02LogP1 = N3.frac (77658016433537364153289) (3687749407439517972321225) := rfl
  have hBridge3 : q11EdgeS003G005082F02LogY = N3.frac (-278671879517) (1920351376035) := rfl
  have hInt4 : (1920351376035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1920351376035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3687749407439517972321225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-278671879517 : Int) * (-278671879517 : Int) * (3687749407439517972321225 : Int) = (77658016433537364153289 : Int) * 1920351376035 * 1920351376035 := rfl
  have hBridge8 : (q11EdgeS003G005082F02LogY * q11EdgeS003G005082F02LogY) = N3.frac (77658016433537364153289) (3687749407439517972321225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082F02LogY ^ 2) = (q11EdgeS003G005082F02LogY * q11EdgeS003G005082F02LogY) := pow_two q11EdgeS003G005082F02LogY
  have hBridge10 : (q11EdgeS003G005082F02LogY ^ 2) = N3.frac (77658016433537364153289) (3687749407439517972321225) := hBridge9.trans hBridge8
  have hInt11 : (3687749407439517972321225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3687749407439517972321225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13599495692070515932780055862520511105214585500625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (77658016433537364153289 : Int) * (77658016433537364153289 : Int) * (13599495692070515932780055862520511105214585500625 : Int) = (6030767516391559311982533346229514003889517521 : Int) * 3687749407439517972321225 * 3687749407439517972321225 := rfl
  have hBridge15 : (q11EdgeS003G005082F02LogP1 * (q11EdgeS003G005082F02LogY ^ 2)) = N3.frac (6030767516391559311982533346229514003889517521) (13599495692070515932780055862520511105214585500625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13599495692070515932780055862520511105214585500625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13599495692070515932780055862520511105214585500625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6030767516391559311982533346229514003889517521 : Int) * 13599495692070515932780055862520511105214585500625 = (6030767516391559311982533346229514003889517521 : Int) * 13599495692070515932780055862520511105214585500625 := rfl
  have hBridge19 : (q11EdgeS003G005082F02LogP1 * (q11EdgeS003G005082F02LogY ^ 2)) = q11EdgeS003G005082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082F02LogY ^ 2) 1 q11EdgeS003G005082F02LogP1 q11EdgeS003G005082F02LogP2 q11EdgeS003G005082F02LogP1_exact hBridge19
theorem q11EdgeS003G005082F02LogP3_exact : (q11EdgeS003G005082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G005082F02LogP3 := by
  have hBridge1 : q11EdgeS003G005082F02LogP3 = N3.frac (468337442894779028192562304108731994527209608235621481428374895276569) (50151532179909322504463770515891418308841001581486186303202859959938265625) := rfl
  have hBridge2 : q11EdgeS003G005082F02LogP2 = N3.frac (6030767516391559311982533346229514003889517521) (13599495692070515932780055862520511105214585500625) := rfl
  have hBridge3 : q11EdgeS003G005082F02LogY = N3.frac (-278671879517) (1920351376035) := rfl
  have hInt4 : (1920351376035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1920351376035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3687749407439517972321225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-278671879517 : Int) * (-278671879517 : Int) * (3687749407439517972321225 : Int) = (77658016433537364153289 : Int) * 1920351376035 * 1920351376035 := rfl
  have hBridge8 : (q11EdgeS003G005082F02LogY * q11EdgeS003G005082F02LogY) = N3.frac (77658016433537364153289) (3687749407439517972321225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082F02LogY ^ 2) = (q11EdgeS003G005082F02LogY * q11EdgeS003G005082F02LogY) := pow_two q11EdgeS003G005082F02LogY
  have hBridge10 : (q11EdgeS003G005082F02LogY ^ 2) = N3.frac (77658016433537364153289) (3687749407439517972321225) := hBridge9.trans hBridge8
  have hInt11 : (13599495692070515932780055862520511105214585500625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3687749407439517972321225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (50151532179909322504463770515891418308841001581486186303202859959938265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6030767516391559311982533346229514003889517521 : Int) * (77658016433537364153289 : Int) * (50151532179909322504463770515891418308841001581486186303202859959938265625 : Int) = (468337442894779028192562304108731994527209608235621481428374895276569 : Int) * 13599495692070515932780055862520511105214585500625 * 3687749407439517972321225 := rfl
  have hBridge15 : (q11EdgeS003G005082F02LogP2 * (q11EdgeS003G005082F02LogY ^ 2)) = N3.frac (468337442894779028192562304108731994527209608235621481428374895276569) (50151532179909322504463770515891418308841001581486186303202859959938265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (50151532179909322504463770515891418308841001581486186303202859959938265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (50151532179909322504463770515891418308841001581486186303202859959938265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (468337442894779028192562304108731994527209608235621481428374895276569 : Int) * 50151532179909322504463770515891418308841001581486186303202859959938265625 = (468337442894779028192562304108731994527209608235621481428374895276569 : Int) * 50151532179909322504463770515891418308841001581486186303202859959938265625 := rfl
  have hBridge19 : (q11EdgeS003G005082F02LogP2 * (q11EdgeS003G005082F02LogY ^ 2)) = q11EdgeS003G005082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082F02LogY ^ 2) 2 q11EdgeS003G005082F02LogP2 q11EdgeS003G005082F02LogP3 q11EdgeS003G005082F02LogP2_exact hBridge19
theorem q11EdgeS003G005082F02LogP4_exact : (q11EdgeS003G005082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G005082F02LogP4 := by
  have hBridge1 : q11EdgeS003G005082F02LogP4 = N3.frac (36370156836763616614736462022455703152381677516027923313733902068448907995757934546165985441) (184946283078644521112124435068509911430931711070684433250128921100977181124640640818328481875390625) := rfl
  have hBridge2 : q11EdgeS003G005082F02LogP3 = N3.frac (468337442894779028192562304108731994527209608235621481428374895276569) (50151532179909322504463770515891418308841001581486186303202859959938265625) := rfl
  have hBridge3 : q11EdgeS003G005082F02LogY = N3.frac (-278671879517) (1920351376035) := rfl
  have hInt4 : (1920351376035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1920351376035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3687749407439517972321225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-278671879517 : Int) * (-278671879517 : Int) * (3687749407439517972321225 : Int) = (77658016433537364153289 : Int) * 1920351376035 * 1920351376035 := rfl
  have hBridge8 : (q11EdgeS003G005082F02LogY * q11EdgeS003G005082F02LogY) = N3.frac (77658016433537364153289) (3687749407439517972321225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082F02LogY ^ 2) = (q11EdgeS003G005082F02LogY * q11EdgeS003G005082F02LogY) := pow_two q11EdgeS003G005082F02LogY
  have hBridge10 : (q11EdgeS003G005082F02LogY ^ 2) = N3.frac (77658016433537364153289) (3687749407439517972321225) := hBridge9.trans hBridge8
  have hInt11 : (50151532179909322504463770515891418308841001581486186303202859959938265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3687749407439517972321225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (184946283078644521112124435068509911430931711070684433250128921100977181124640640818328481875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (468337442894779028192562304108731994527209608235621481428374895276569 : Int) * (77658016433537364153289 : Int) * (184946283078644521112124435068509911430931711070684433250128921100977181124640640818328481875390625 : Int) = (36370156836763616614736462022455703152381677516027923313733902068448907995757934546165985441 : Int) * 50151532179909322504463770515891418308841001581486186303202859959938265625 * 3687749407439517972321225 := rfl
  have hBridge15 : (q11EdgeS003G005082F02LogP3 * (q11EdgeS003G005082F02LogY ^ 2)) = N3.frac (36370156836763616614736462022455703152381677516027923313733902068448907995757934546165985441) (184946283078644521112124435068509911430931711070684433250128921100977181124640640818328481875390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (184946283078644521112124435068509911430931711070684433250128921100977181124640640818328481875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (184946283078644521112124435068509911430931711070684433250128921100977181124640640818328481875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (36370156836763616614736462022455703152381677516027923313733902068448907995757934546165985441 : Int) * 184946283078644521112124435068509911430931711070684433250128921100977181124640640818328481875390625 = (36370156836763616614736462022455703152381677516027923313733902068448907995757934546165985441 : Int) * 184946283078644521112124435068509911430931711070684433250128921100977181124640640818328481875390625 := rfl
  have hBridge19 : (q11EdgeS003G005082F02LogP3 * (q11EdgeS003G005082F02LogY ^ 2)) = q11EdgeS003G005082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082F02LogY ^ 2) 3 q11EdgeS003G005082F02LogP3 q11EdgeS003G005082F02LogP4 q11EdgeS003G005082F02LogP3_exact hBridge19
theorem q11EdgeS003G005082F02LogP5_exact : (q11EdgeS003G005082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G005082F02LogP5 := by
  have hBridge1 : q11EdgeS003G005082F02LogP5 = N3.frac (2824434237319720256137291613133364681856798629056791797866968975158783629345540868442993619024020719200755266265449) (682035545831412682422108992144157132860240267947316673821972221106425026024547276812730982455196869867687385798234853515625) := rfl
  have hBridge2 : q11EdgeS003G005082F02LogP4 = N3.frac (36370156836763616614736462022455703152381677516027923313733902068448907995757934546165985441) (184946283078644521112124435068509911430931711070684433250128921100977181124640640818328481875390625) := rfl
  have hBridge3 : q11EdgeS003G005082F02LogY = N3.frac (-278671879517) (1920351376035) := rfl
  have hInt4 : (1920351376035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1920351376035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3687749407439517972321225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-278671879517 : Int) * (-278671879517 : Int) * (3687749407439517972321225 : Int) = (77658016433537364153289 : Int) * 1920351376035 * 1920351376035 := rfl
  have hBridge8 : (q11EdgeS003G005082F02LogY * q11EdgeS003G005082F02LogY) = N3.frac (77658016433537364153289) (3687749407439517972321225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082F02LogY ^ 2) = (q11EdgeS003G005082F02LogY * q11EdgeS003G005082F02LogY) := pow_two q11EdgeS003G005082F02LogY
  have hBridge10 : (q11EdgeS003G005082F02LogY ^ 2) = N3.frac (77658016433537364153289) (3687749407439517972321225) := hBridge9.trans hBridge8
  have hInt11 : (184946283078644521112124435068509911430931711070684433250128921100977181124640640818328481875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3687749407439517972321225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (682035545831412682422108992144157132860240267947316673821972221106425026024547276812730982455196869867687385798234853515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (36370156836763616614736462022455703152381677516027923313733902068448907995757934546165985441 : Int) * (77658016433537364153289 : Int) * (682035545831412682422108992144157132860240267947316673821972221106425026024547276812730982455196869867687385798234853515625 : Int) = (2824434237319720256137291613133364681856798629056791797866968975158783629345540868442993619024020719200755266265449 : Int) * 184946283078644521112124435068509911430931711070684433250128921100977181124640640818328481875390625 * 3687749407439517972321225 := rfl
  have hBridge15 : (q11EdgeS003G005082F02LogP4 * (q11EdgeS003G005082F02LogY ^ 2)) = N3.frac (2824434237319720256137291613133364681856798629056791797866968975158783629345540868442993619024020719200755266265449) (682035545831412682422108992144157132860240267947316673821972221106425026024547276812730982455196869867687385798234853515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (682035545831412682422108992144157132860240267947316673821972221106425026024547276812730982455196869867687385798234853515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (682035545831412682422108992144157132860240267947316673821972221106425026024547276812730982455196869867687385798234853515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2824434237319720256137291613133364681856798629056791797866968975158783629345540868442993619024020719200755266265449 : Int) * 682035545831412682422108992144157132860240267947316673821972221106425026024547276812730982455196869867687385798234853515625 = (2824434237319720256137291613133364681856798629056791797866968975158783629345540868442993619024020719200755266265449 : Int) * 682035545831412682422108992144157132860240267947316673821972221106425026024547276812730982455196869867687385798234853515625 := rfl
  have hBridge19 : (q11EdgeS003G005082F02LogP4 * (q11EdgeS003G005082F02LogY ^ 2)) = q11EdgeS003G005082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082F02LogY ^ 2) 4 q11EdgeS003G005082F02LogP4 q11EdgeS003G005082F02LogP5 q11EdgeS003G005082F02LogP4_exact hBridge19
theorem q11EdgeS003G005082F02LogP6_exact : (q11EdgeS003G005082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G005082F02LogP6 := by
  have hBridge1 : q11EdgeS003G005082F02LogP6 = N3.frac (219339960417220407238530535157045470997646176352565844184663969937937531691604425636133510571860157439276003829979235660589457747000411761) (2515176179992480321729234183751924056321377097685812408132162389347087291821478337842881150907269005107265544382985285358247623484317561133056640625) := rfl
  have hBridge2 : q11EdgeS003G005082F02LogP5 = N3.frac (2824434237319720256137291613133364681856798629056791797866968975158783629345540868442993619024020719200755266265449) (682035545831412682422108992144157132860240267947316673821972221106425026024547276812730982455196869867687385798234853515625) := rfl
  have hBridge3 : q11EdgeS003G005082F02LogY = N3.frac (-278671879517) (1920351376035) := rfl
  have hInt4 : (1920351376035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1920351376035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3687749407439517972321225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-278671879517 : Int) * (-278671879517 : Int) * (3687749407439517972321225 : Int) = (77658016433537364153289 : Int) * 1920351376035 * 1920351376035 := rfl
  have hBridge8 : (q11EdgeS003G005082F02LogY * q11EdgeS003G005082F02LogY) = N3.frac (77658016433537364153289) (3687749407439517972321225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082F02LogY ^ 2) = (q11EdgeS003G005082F02LogY * q11EdgeS003G005082F02LogY) := pow_two q11EdgeS003G005082F02LogY
  have hBridge10 : (q11EdgeS003G005082F02LogY ^ 2) = N3.frac (77658016433537364153289) (3687749407439517972321225) := hBridge9.trans hBridge8
  have hInt11 : (682035545831412682422108992144157132860240267947316673821972221106425026024547276812730982455196869867687385798234853515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3687749407439517972321225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2515176179992480321729234183751924056321377097685812408132162389347087291821478337842881150907269005107265544382985285358247623484317561133056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2824434237319720256137291613133364681856798629056791797866968975158783629345540868442993619024020719200755266265449 : Int) * (77658016433537364153289 : Int) * (2515176179992480321729234183751924056321377097685812408132162389347087291821478337842881150907269005107265544382985285358247623484317561133056640625 : Int) = (219339960417220407238530535157045470997646176352565844184663969937937531691604425636133510571860157439276003829979235660589457747000411761 : Int) * 682035545831412682422108992144157132860240267947316673821972221106425026024547276812730982455196869867687385798234853515625 * 3687749407439517972321225 := rfl
  have hBridge15 : (q11EdgeS003G005082F02LogP5 * (q11EdgeS003G005082F02LogY ^ 2)) = N3.frac (219339960417220407238530535157045470997646176352565844184663969937937531691604425636133510571860157439276003829979235660589457747000411761) (2515176179992480321729234183751924056321377097685812408132162389347087291821478337842881150907269005107265544382985285358247623484317561133056640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2515176179992480321729234183751924056321377097685812408132162389347087291821478337842881150907269005107265544382985285358247623484317561133056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2515176179992480321729234183751924056321377097685812408132162389347087291821478337842881150907269005107265544382985285358247623484317561133056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (219339960417220407238530535157045470997646176352565844184663969937937531691604425636133510571860157439276003829979235660589457747000411761 : Int) * 2515176179992480321729234183751924056321377097685812408132162389347087291821478337842881150907269005107265544382985285358247623484317561133056640625 = (219339960417220407238530535157045470997646176352565844184663969937937531691604425636133510571860157439276003829979235660589457747000411761 : Int) * 2515176179992480321729234183751924056321377097685812408132162389347087291821478337842881150907269005107265544382985285358247623484317561133056640625 := rfl
  have hBridge19 : (q11EdgeS003G005082F02LogP5 * (q11EdgeS003G005082F02LogY ^ 2)) = q11EdgeS003G005082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082F02LogY ^ 2) 5 q11EdgeS003G005082F02LogP5 q11EdgeS003G005082F02LogP6 q11EdgeS003G005082F02LogP5_exact hBridge19
def q11EdgeS003G005082F02LogPositive : QI := ⟨((218077302335 : Rat) / 68719476736), ((3489236837419 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G005082F02LogPositive_exact : logPos q11EdgeS003G005082F02LogArgument q11EdgeS003G005082F02LogK = q11EdgeS003G005082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G005082F02LogArgument q11EdgeS003G005082F02LogK q11EdgeS003G005082F02LogDown q11EdgeS003G005082F02LogUp q11EdgeS003G005082F02LogY q11EdgeS003G005082F02LogH0 q11EdgeS003G005082F02LogP6 q11EdgeS003G005082F02LogPositive
    q11EdgeS003G005082F02LogDown_exact q11EdgeS003G005082F02LogUp_exact q11EdgeS003G005082F02LogY_exact q11EdgeS003G005082F02LogH0_exact q11EdgeS003G005082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G005082F02LogDown = N3.frac (820839748259) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G005082F02LogUp = N3.frac (205209937065) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G005082F02LogY = N3.frac (-278671879517) (1920351376035) := rfl
  have hBridge7 : q11EdgeS003G005082F02LogH0 = N3.frac (52890105099598588402064356334039456134919960937728954409066569149737703034987803619773445034298849112940837350436263548355068) (52516737029018776546502392395100099230238500631943383884291861025194727003890140314580285649050158979811928706464083720703125) := rfl
  have hBridge8 : q11EdgeS003G005082F02LogP6 = N3.frac (219339960417220407238530535157045470997646176352565844184663969937937531691604425636133510571860157439276003829979235660589457747000411761) (2515176179992480321729234183751924056321377097685812408132162389347087291821478337842881150907269005107265544382985285358247623484317561133056640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (820839748259 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 820839748258 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G005082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1920351376035 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1920351376034 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-278671879517 : Int) * 1 < (0 : Int) * 1920351376035 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 278671879516 rfl
  have hBridge16 : q11EdgeS003G005082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G005082F02LogY) = N3.frac (278671879517) (1920351376035) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-278671879517) (1920351376035))
  have hInt18 : (1920351376035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (52516737029018776546502392395100099230238500631943383884291861025194727003890140314580285649050158979811928706464083720703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (100850588218544445266928054402349994948353548969787694318414118541283679805746603751073479319636835887617349076965620772357688711474609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-278671879517 : Int) * (52890105099598588402064356334039456134919960937728954409066569149737703034987803619773445034298849112940837350436263548355068 : Int) * (100850588218544445266928054402349994948353548969787694318414118541283679805746603751073479319636835887617349076965620772357688711474609375 : Int) = (-14738984995956805112243351862399599125954621850877149522685784890528254312318446445893961953434150812573211351669867942934862413232342156 : Int) * 1920351376035 * 52516737029018776546502392395100099230238500631943383884291861025194727003890140314580285649050158979811928706464083720703125 := rfl
  have hBridge22 : (q11EdgeS003G005082F02LogY * q11EdgeS003G005082F02LogH0) = N3.frac (-14738984995956805112243351862399599125954621850877149522685784890528254312318446445893961953434150812573211351669867942934862413232342156) (100850588218544445266928054402349994948353548969787694318414118541283679805746603751073479319636835887617349076965620772357688711474609375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (100850588218544445266928054402349994948353548969787694318414118541283679805746603751073479319636835887617349076965620772357688711474609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (100850588218544445266928054402349994948353548969787694318414118541283679805746603751073479319636835887617349076965620772357688711474609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-14738984995956805112243351862399599125954621850877149522685784890528254312318446445893961953434150812573211351669867942934862413232342156 : Int) * (100850588218544445266928054402349994948353548969787694318414118541283679805746603751073479319636835887617349076965620772357688711474609375 : Int) = (-29477969991913610224486703724799198251909243701754299045371569781056508624636892891787923906868301625146422703339735885869724826464684312 : Int) * 1 * 100850588218544445266928054402349994948353548969787694318414118541283679805746603751073479319636835887617349076965620772357688711474609375 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G005082F02LogY * q11EdgeS003G005082F02LogH0)) = N3.frac (-29477969991913610224486703724799198251909243701754299045371569781056508624636892891787923906868301625146422703339735885869724826464684312) (100850588218544445266928054402349994948353548969787694318414118541283679805746603751073479319636835887617349076965620772357688711474609375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1920351376035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2515176179992480321729234183751924056321377097685812408132162389347087291821478337842881150907269005107265544382985285358247623484317561133056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4830022038219014421785394375454767400635575349727084472053475068522752506068637527644521431773738522641642830932009157778867961694377809764780553549813232421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (278671879517 : Int) * (219339960417220407238530535157045470997646176352565844184663969937937531691604425636133510571860157439276003829979235660589457747000411761 : Int) * (4830022038219014421785394375454767400635575349727084472053475068522752506068637527644521431773738522641642830932009157778867961694377809764780553549813232421875 : Int) = (61123879022651194378009455973409708167546573047117963444438072929675837799035157701296583739807659564490573783017204112619535274472461014410781799437 : Int) * 1920351376035 * 2515176179992480321729234183751924056321377097685812408132162389347087291821478337842881150907269005107265544382985285358247623484317561133056640625 := rfl
  have hBridge32 : ((-q11EdgeS003G005082F02LogY) * q11EdgeS003G005082F02LogP6) = N3.frac (61123879022651194378009455973409708167546573047117963444438072929675837799035157701296583739807659564490573783017204112619535274472461014410781799437) (4830022038219014421785394375454767400635575349727084472053475068522752506068637527644521431773738522641642830932009157778867961694377809764780553549813232421875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1920351376035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1920351376035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3687749407439517972321225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-278671879517 : Int) * (-278671879517 : Int) * (3687749407439517972321225 : Int) = (77658016433537364153289 : Int) * 1920351376035 * 1920351376035 := rfl
  have hBridge37 : (q11EdgeS003G005082F02LogY * q11EdgeS003G005082F02LogY) = N3.frac (77658016433537364153289) (3687749407439517972321225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G005082F02LogY ^ 2) = (q11EdgeS003G005082F02LogY * q11EdgeS003G005082F02LogY) := pow_two q11EdgeS003G005082F02LogY
  have hBridge39 : (q11EdgeS003G005082F02LogY ^ 2) = N3.frac (77658016433537364153289) (3687749407439517972321225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3687749407439517972321225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3687749407439517972321225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3687749407439517972321225 - (77658016433537364153289 : Int) * 1) * (3687749407439517972321225 : Int) = (3610091391005980608167936 : Int) * 1 * 3687749407439517972321225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G005082F02LogY ^ 2)) = N3.frac (3610091391005980608167936) (3687749407439517972321225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4830022038219014421785394375454767400635575349727084472053475068522752506068637527644521431773738522641642830932009157778867961694377809764780553549813232421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3687749407439517972321225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4728309614359175016372060302014179207141228520815955921170002957941223620951227395406537368005997924557329426569118013554683936777373990672355924377600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3610091391005980608167936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (61123879022651194378009455973409708167546573047117963444438072929675837799035157701296583739807659564490573783017204112619535274472461014410781799437 : Int) * 3687749407439517972321225 * (4728309614359175016372060302014179207141228520815955921170002957941223620951227395406537368005997924557329426569118013554683936777373990672355924377600000000000 : Int) = (61123879022651194378009455973409708167546573047117963444438072929675837799035157701296583739807659564490573783017204112619535274472461014410781799437 : Int) * 4830022038219014421785394375454767400635575349727084472053475068522752506068637527644521431773738522641642830932009157778867961694377809764780553549813232421875 * (3610091391005980608167936 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G005082F02LogY) * q11EdgeS003G005082F02LogP6) / ((1 : Rat) - (q11EdgeS003G005082F02LogY ^ 2))) = N3.frac (61123879022651194378009455973409708167546573047117963444438072929675837799035157701296583739807659564490573783017204112619535274472461014410781799437) (4728309614359175016372060302014179207141228520815955921170002957941223620951227395406537368005997924557329426569118013554683936777373990672355924377600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4728309614359175016372060302014179207141228520815955921170002957941223620951227395406537368005997924557329426569118013554683936777373990672355924377600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2364154807179587508186030151007089603570614260407977960585001478970611810475613697703268684002998962278664713284559006777341968388686995336177962188800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (61123879022651194378009455973409708167546573047117963444438072929675837799035157701296583739807659564490573783017204112619535274472461014410781799437 : Int) * (2364154807179587508186030151007089603570614260407977960585001478970611810475613697703268684002998962278664713284559006777341968388686995336177962188800000000000 : Int) = (61123879022651194378009455973409708167546573047117963444438072929675837799035157701296583739807659564490573783017204112619535274472461014410781799437 : Int) * 1 * 4728309614359175016372060302014179207141228520815955921170002957941223620951227395406537368005997924557329426569118013554683936777373990672355924377600000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G005082F02LogY) * q11EdgeS003G005082F02LogP6) / ((1 : Rat) - (q11EdgeS003G005082F02LogY ^ 2)))) = N3.frac (61123879022651194378009455973409708167546573047117963444438072929675837799035157701296583739807659564490573783017204112619535274472461014410781799437) (2364154807179587508186030151007089603570614260407977960585001478970611810475613697703268684002998962278664713284559006777341968388686995336177962188800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS003G005082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS003G005082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G005082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G005082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((205209937065 : Int) * 1099511627776 - (820839748259 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G005082F02LogUp - q11EdgeS003G005082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (820839748259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (820839748259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (820839748259 : Int) = (1 : Int) * 1099511627776 * (820839748259 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G005082F02LogUp - q11EdgeS003G005082F02LogDown) / q11EdgeS003G005082F02LogDown) = N3.frac (1) (820839748259) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (100850588218544445266928054402349994948353548969787694318414118541283679805746603751073479319636835887617349076965620772357688711474609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2364154807179587508186030151007089603570614260407977960585001478970611810475613697703268684002998962278664713284559006777341968388686995336177962188800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (36407984030565647626064864325509179894987459610282860593009022776147421881324450944630337733646184019091436584582208704371066313185779728177140617707520000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-29477969991913610224486703724799198251909243701754299045371569781056508624636892891787923906868301625146422703339735885869724826464684312 : Int) * 2364154807179587508186030151007089603570614260407977960585001478970611810475613697703268684002998962278664713284559006777341968388686995336177962188800000000000 - (61123879022651194378009455973409708167546573047117963444438072929675837799035157701296583739807659564490573783017204112619535274472461014410781799437 : Int) * 100850588218544445266928054402349994948353548969787694318414118541283679805746603751073479319636835887617349076965620772357688711474609375) * (36407984030565647626064864325509179894987459610282860593009022776147421881324450944630337733646184019091436584582208704371066313185779728177140617707520000000000 : Int) = (-10641816570155303744474512128625812605567446801901317142598088095839427143917764129736817121105880660035889389757487463088826647116751568153708839939025531773333 : Int) * 100850588218544445266928054402349994948353548969787694318414118541283679805746603751073479319636835887617349076965620772357688711474609375 * 2364154807179587508186030151007089603570614260407977960585001478970611810475613697703268684002998962278664713284559006777341968388686995336177962188800000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G005082F02LogY * q11EdgeS003G005082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G005082F02LogY) * q11EdgeS003G005082F02LogP6) / ((1 : Rat) - (q11EdgeS003G005082F02LogY ^ 2))))) = N3.frac (-10641816570155303744474512128625812605567446801901317142598088095839427143917764129736817121105880660035889389757487463088826647116751568153708839939025531773333) (36407984030565647626064864325509179894987459610282860593009022776147421881324450944630337733646184019091436584582208704371066313185779728177140617707520000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G005082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (36407984030565647626064864325509179894987459610282860593009022776147421881324450944630337733646184019091436584582208704371066313185779728177140617707520000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (355546719048492652598289690678800584911986910256668560478603738048314666809809091256155641930138515811439810396310631878623694464704880157979888844800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-10641816570155303744474512128625812605567446801901317142598088095839427143917764129736817121105880660035889389757487463088826647116751568153708839939025531773333 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 36407984030565647626064864325509179894987459610282860593009022776147421881324450944630337733646184019091436584582208704371066313185779728177140617707520000000000) * (355546719048492652598289690678800584911986910256668560478603738048314666809809091256155641930138515811439810396310631878623694464704880157979888844800000000000000000000 : Int) = (1128307039386085526915523883012305154104937848936712355110954142691346908104953783394362658997165031032169950926365578249873608583823101961691730885653105615600058379283 : Int) * 36407984030565647626064864325509179894987459610282860593009022776147421881324450944630337733646184019091436584582208704371066313185779728177140617707520000000000 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G005082F02LogY * q11EdgeS003G005082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G005082F02LogY) * q11EdgeS003G005082F02LogP6) / ((1 : Rat) - (q11EdgeS003G005082F02LogY ^ 2))))) + ((q11EdgeS003G005082F02LogK : Rat) * L2.lo)) = N3.frac (1128307039386085526915523883012305154104937848936712355110954142691346908104953783394362658997165031032169950926365578249873608583823101961691730885653105615600058379283) (355546719048492652598289690678800584911986910256668560478603738048314666809809091256155641930138515811439810396310631878623694464704880157979888844800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (100850588218544445266928054402349994948353548969787694318414118541283679805746603751073479319636835887617349076965620772357688711474609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2364154807179587508186030151007089603570614260407977960585001478970611810475613697703268684002998962278664713284559006777341968388686995336177962188800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (60679973384276079376774773875848633158312432683804767655015037960245703135540751574383896222743640031819060974303681173951777188642966213628567696179200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-29477969991913610224486703724799198251909243701754299045371569781056508624636892891787923906868301625146422703339735885869724826464684312 : Int) * 2364154807179587508186030151007089603570614260407977960585001478970611810475613697703268684002998962278664713284559006777341968388686995336177962188800000000000 + (61123879022651194378009455973409708167546573047117963444438072929675837799035157701296583739807659564490573783017204112619535274472461014410781799437 : Int) * 100850588218544445266928054402349994948353548969787694318414118541283679805746603751073479319636835887617349076965620772357688711474609375) * (60679973384276079376774773875848633158312432683804767655015037960245703135540751574383896222743640031819060974303681173951777188642966213628567696179200000000000 : Int) = (-17736360947121147117628092236305202269310712983901471154578091369584557496139580542544223773176576468083022458618629650953161267413449802833261734491955753917789 : Int) * 100850588218544445266928054402349994948353548969787694318414118541283679805746603751073479319636835887617349076965620772357688711474609375 * 2364154807179587508186030151007089603570614260407977960585001478970611810475613697703268684002998962278664713284559006777341968388686995336177962188800000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G005082F02LogY * q11EdgeS003G005082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G005082F02LogY) * q11EdgeS003G005082F02LogP6) / ((1 : Rat) - (q11EdgeS003G005082F02LogY ^ 2))))) = N3.frac (-17736360947121147117628092236305202269310712983901471154578091369584557496139580542544223773176576468083022458618629650953161267413449802833261734491955753917789) (60679973384276079376774773875848633158312432683804767655015037960245703135540751574383896222743640031819060974303681173951777188642966213628567696179200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (60679973384276079376774773875848633158312432683804767655015037960245703135540751574383896222743640031819060974303681173951777188642966213628567696179200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (820839748259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (60679973384276079376774773875848633158312432683804767655015037960245703135540751574383896222743640031819060974303681173951777188642966213628567696179200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-17736360947121147117628092236305202269310712983901471154578091369584557496139580542544223773176576468083022458618629650953161267413449802833261734491955753917789 : Int) * 820839748259 + (1 : Int) * 60679973384276079376774773875848633158312432683804767655015037960245703135540751574383896222743640031819060974303681173951777188642966213628567696179200000000000) * (60679973384276079376774773875848633158312432683804767655015037960245703135540751574383896222743640031819060974303681173951777188642966213628567696179200000000000 : Int) = (-17736360947047222854685199642275306933367373966711251429458812839167775219920789181584357354663692155580277278333320100762606280211979589059620035983155753917789 : Int) * 60679973384276079376774773875848633158312432683804767655015037960245703135540751574383896222743640031819060974303681173951777188642966213628567696179200000000000 * 820839748259 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G005082F02LogY * q11EdgeS003G005082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G005082F02LogY) * q11EdgeS003G005082F02LogP6) / ((1 : Rat) - (q11EdgeS003G005082F02LogY ^ 2))))) + ((q11EdgeS003G005082F02LogUp - q11EdgeS003G005082F02LogDown) / q11EdgeS003G005082F02LogDown)) = N3.frac (-17736360947047222854685199642275306933367373966711251429458812839167775219920789181584357354663692155580277278333320100762606280211979589059620035983155753917789) (60679973384276079376774773875848633158312432683804767655015037960245703135540751574383896222743640031819060974303681173951777188642966213628567696179200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G005082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (60679973384276079376774773875848633158312432683804767655015037960245703135540751574383896222743640031819060974303681173951777188642966213628567696179200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (118515573016164217532763230226266861637328970085556186826201246016104888936603030418718547310046171937146603465436877292874564821568293385993296281600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-17736360947047222854685199642275306933367373966711251429458812839167775219920789181584357354663692155580277278333320100762606280211979589059620035983155753917789 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 60679973384276079376774773875848633158312432683804767655015037960245703135540751574383896222743640031819060974303681173951777188642966213628567696179200000000000) * (118515573016164217532763230226266861637328970085556186826201246016104888936603030418718547310046171937146603465436877292874564821568293385993296281600000000000000000000 : Int) = (376102346468301197877588144153234064010491479409575056470571099941354491226815114434406497718177040361670174760044145623417244729479038083063233699889124326500622659919 : Int) * 60679973384276079376774773875848633158312432683804767655015037960245703135540751574383896222743640031819060974303681173951777188642966213628567696179200000000000 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G005082F02LogY * q11EdgeS003G005082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G005082F02LogY) * q11EdgeS003G005082F02LogP6) / ((1 : Rat) - (q11EdgeS003G005082F02LogY ^ 2))))) + ((q11EdgeS003G005082F02LogUp - q11EdgeS003G005082F02LogDown) / q11EdgeS003G005082F02LogDown)) + ((q11EdgeS003G005082F02LogK : Rat) * L2.hi)) = N3.frac (376102346468301197877588144153234064010491479409575056470571099941354491226815114434406497718177040361670174760044145623417244729479038083063233699889124326500622659919) (118515573016164217532763230226266861637328970085556186826201246016104888936603030418718547310046171937146603465436877292874564821568293385993296281600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (355546719048492652598289690678800584911986910256668560478603738048314666809809091256155641930138515811439810396310631878623694464704880157979888844800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3489236837360 : Int) * 355546719048492652598289690678800584911986910256668560478603738048314666809809091256155641930138515811439810396310631878623694464704880157979888844800000000000000000000 ≤ (1128307039386085526915523883012305154104937848936712355110954142691346908104953783394362658997165031032169950926365578249873608583823101961691730885653105615600058379283 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27269796388818205473009731535401906020238559828547622678045582821987629181264055807414062854138029301298668861897576676630790945729301489084398550066727606079725764608 rfl
  have hInt115 : (1128307039386085526915523883012305154104937848936712355110954142691346908104953783394362658997165031032169950926365578249873608583823101961691730885653105615600058379283 : Int) * 1099511627776 < ((3489236837360 : Int)+1) * 355546719048492652598289690678800584911986910256668560478603738048314666809809091256155641930138515811439810396310631878623694464704880157979888844800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 328276922659674447125279959143398678891748350428120937800558155226327037628545035448741579076000486510141141534413055201992903518975578668895490294733272393920274235391 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G005082F02LogY * q11EdgeS003G005082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G005082F02LogY) * q11EdgeS003G005082F02LogP6) / ((1 : Rat) - (q11EdgeS003G005082F02LogY ^ 2))))) + ((q11EdgeS003G005082F02LogK : Rat) * L2.lo))) = N3.frac (3489236837360) 1099511627776 := root129_rdn_cert (3489236837360 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (118515573016164217532763230226266861637328970085556186826201246016104888936603030418718547310046171937146603465436877292874564821568293385993296281600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3489236837419 : Int)-1) * 118515573016164217532763230226266861637328970085556186826201246016104888936603030418718547310046171937146603465436877292874564821568293385993296281600000000000000000000 < (376102346468301197877588144153234064010491479409575056470571099941354491226815114434406497718177040361670174760044145623417244729479038083063233699889124326500622659919 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32081086482256533544114042977340393203059537406761068816660218922902733649645562219351281883148257685039962923297151956464446132734925544347014041139314685090562310143 rfl
  have hInt119 : (376102346468301197877588144153234064010491479409575056470571099941354491226815114434406497718177040361670174760044145623417244729479038083063233699889124326500622659919 : Int) * 1099511627776 ≤ (3489236837419 : Int) * 118515573016164217532763230226266861637328970085556186826201246016104888936603030418718547310046171937146603465436877292874564821568293385993296281600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 86434486533907683988649187248926468434269432678795118009541027093202155286957468199367265426897914252106640542139725336410118688833367841646282240460685314909437689856 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G005082F02LogY * q11EdgeS003G005082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G005082F02LogY) * q11EdgeS003G005082F02LogP6) / ((1 : Rat) - (q11EdgeS003G005082F02LogY ^ 2))))) + ((q11EdgeS003G005082F02LogUp - q11EdgeS003G005082F02LogDown) / q11EdgeS003G005082F02LogDown)) + ((q11EdgeS003G005082F02LogK : Rat) * L2.hi))) = N3.frac (3489236837419) 1099511627776 := root129_rup_cert (3489236837419 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G005082F02LogPositive.lo = N3.frac (218077302335) (68719476736) := rfl
  have hBridge122 : q11EdgeS003G005082F02LogPositive.hi = N3.frac (3489236837419) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3489236837360 : Int) * 68719476736 = (218077302335 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G005082F02LogY * q11EdgeS003G005082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G005082F02LogY) * q11EdgeS003G005082F02LogP6) / ((1 : Rat) - (q11EdgeS003G005082F02LogY ^ 2))))) + ((q11EdgeS003G005082F02LogK : Rat) * L2.lo))) = q11EdgeS003G005082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3489236837419 : Int) * 1099511627776 = (3489236837419 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G005082F02LogY * q11EdgeS003G005082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G005082F02LogY) * q11EdgeS003G005082F02LogP6) / ((1 : Rat) - (q11EdgeS003G005082F02LogY ^ 2))))) + ((q11EdgeS003G005082F02LogUp - q11EdgeS003G005082F02LogDown) / q11EdgeS003G005082F02LogDown)) + ((q11EdgeS003G005082F02LogK : Rat) * L2.hi))) = q11EdgeS003G005082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G005082F02LogValue : QI := ⟨((218077302335 : Rat) / 68719476736), ((3489236837419 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G005082F02LogValue_exact : logI q11EdgeS003G005082F02LogArgument = q11EdgeS003G005082F02LogValue := by
  refine q11LogI082_exact q11EdgeS003G005082F02LogArgument q11EdgeS003G005082F02LogK q11EdgeS003G005082F02LogPositive q11EdgeS003G005082F02LogValue q11EdgeS003G005082F02LogK_exact q11EdgeS003G005082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G005082F02LogArgument = N3.frac (60842756235197318373734599516318256484121) (2546832302238645700942492969128025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2546832302238645700942492969128025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2546832302238645700942492969128024999999 rfl
  have hInt7 : (0 : Int) * 2546832302238645700942492969128025000000 < (60842756235197318373734599516318256484121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60842756235197318373734599516318256484120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G005082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G005082F02LogPositive.lo = N3.frac (218077302335) (68719476736) := rfl
  have hBridge10 : q11EdgeS003G005082F02LogPositive.hi = N3.frac (3489236837419) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G005082F02LogValue.lo = N3.frac (218077302335) (68719476736) := rfl
  have hBridge12 : q11EdgeS003G005082F02LogValue.hi = N3.frac (3489236837419) (1099511627776) := rfl
  have hInt13 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (218077302335 : Int) * 68719476736 = (218077302335 : Int) * 68719476736 := rfl
  have hBridge16 : q11EdgeS003G005082F02LogPositive.lo = q11EdgeS003G005082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3489236837419 : Int) * 1099511627776 = (3489236837419 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G005082F02LogPositive.hi = q11EdgeS003G005082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G005082F02AtanMagnitude : Rat := ((246415359419373977989 : Rat) / 11055626505000000000)
def q11EdgeS003G005082F02AtanReduced : Rat := ((11055626505000000000 : Rat) / 246415359419373977989)
def q11EdgeS003G005082F02AtanRatio : Rat := ((11055626505000000000 : Rat) / 246415359419373977989)
def q11EdgeS003G005082F02AtanDown : Rat := ((12332621963 : Rat) / 274877906944)
def q11EdgeS003G005082F02AtanUp : Rat := ((49330487853 : Rat) / 1099511627776)
def q11EdgeS003G005082F02AtanIndex : Nat := 0
theorem q11EdgeS003G005082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G005082F02AtanArgument = q11EdgeS003G005082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS003G005082F02AtanArgument = N3.frac (246415359419373977989) (11055626505000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (11055626505000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11055626504999999999 rfl
  have hInt5 : (0 : Int) * 11055626505000000000 ≤ (246415359419373977989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 246415359419373977989 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G005082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G005082F02AtanMagnitude = N3.frac (246415359419373977989) (11055626505000000000) := rfl
  have hInt8 : (11055626505000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11055626505000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (246415359419373977989 : Int) * 11055626505000000000 = (246415359419373977989 : Int) * 11055626505000000000 := rfl
  have hBridge11 : q11EdgeS003G005082F02AtanArgument = q11EdgeS003G005082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G005082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS003G005082F02AtanMagnitude = q11EdgeS003G005082F02AtanReduced := by
  have hBridge1 : q11EdgeS003G005082F02AtanMagnitude = N3.frac (246415359419373977989) (11055626505000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (11055626505000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11055626504999999999 rfl
  have hInt5 : (1 : Int) * 11055626505000000000 < (246415359419373977989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 235359732914373977988 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G005082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (11055626505000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (246415359419373977989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (246415359419373977989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 11055626505000000000 * (246415359419373977989 : Int) = (11055626505000000000 : Int) * 1 * (246415359419373977989 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G005082F02AtanMagnitude) = N3.frac (11055626505000000000) (246415359419373977989) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G005082F02AtanReduced = N3.frac (11055626505000000000) (246415359419373977989) := rfl
  have hInt14 : (246415359419373977989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (246415359419373977989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11055626505000000000 : Int) * 246415359419373977989 = (11055626505000000000 : Int) * 246415359419373977989 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G005082F02AtanMagnitude) = q11EdgeS003G005082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G005082F02AtanIndex_exact : atIdx q11EdgeS003G005082F02AtanReduced = q11EdgeS003G005082F02AtanIndex := by
  have hBridge1 : q11EdgeS003G005082F02AtanReduced = N3.frac (11055626505000000000) (246415359419373977989) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (246415359419373977989 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 246415359419373977988 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (11055626505000000000 : Int) * 8 < (1 : Int) * 246415359419373977989 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 157970347379373977988 rfl
  have hBridge13 : q11EdgeS003G005082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G005082F02AtanIndex]
theorem q11EdgeS003G005082F02AtanRatio_exact : (q11EdgeS003G005082F02AtanReduced - (q11EdgeS003G005082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS003G005082F02AtanReduced * ((q11EdgeS003G005082F02AtanIndex : Rat) / 4)) = q11EdgeS003G005082F02AtanRatio := by
  have hBridge1 : q11EdgeS003G005082F02AtanReduced = N3.frac (11055626505000000000) (246415359419373977989) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G005082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G005082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G005082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G005082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (246415359419373977989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (246415359419373977989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((11055626505000000000 : Int) * 1 - (0 : Int) * 246415359419373977989) * (246415359419373977989 : Int) = (11055626505000000000 : Int) * 246415359419373977989 * 1 := rfl
  have hBridge16 : (q11EdgeS003G005082F02AtanReduced - ((q11EdgeS003G005082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (11055626505000000000) (246415359419373977989) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (246415359419373977989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11055626505000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 246415359419373977989 * 1 := rfl
  have hBridge22 : (q11EdgeS003G005082F02AtanReduced * ((q11EdgeS003G005082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G005082F02AtanReduced * ((q11EdgeS003G005082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (246415359419373977989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (246415359419373977989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (11055626505000000000 : Int) * 1 * (246415359419373977989 : Int) = (11055626505000000000 : Int) * 246415359419373977989 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G005082F02AtanReduced - ((q11EdgeS003G005082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G005082F02AtanReduced * ((q11EdgeS003G005082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (11055626505000000000) (246415359419373977989) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G005082F02AtanRatio = N3.frac (11055626505000000000) (246415359419373977989) := rfl
  have hInt35 : (246415359419373977989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (246415359419373977989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (11055626505000000000 : Int) * 246415359419373977989 = (11055626505000000000 : Int) * 246415359419373977989 := rfl
  have hBridge38 : ((q11EdgeS003G005082F02AtanReduced - ((q11EdgeS003G005082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G005082F02AtanReduced * ((q11EdgeS003G005082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G005082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G005082F02AtanDown_exact : rdn q11EdgeS003G005082F02AtanRatio = q11EdgeS003G005082F02AtanDown := by
  have hBridge1 : q11EdgeS003G005082F02AtanRatio = N3.frac (11055626505000000000) (246415359419373977989) := rfl
  have hInt2 : 0 < (246415359419373977989 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (49330487852 : Int) * 246415359419373977989 ≤ (11055626505000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 212398008248720110372 rfl
  have hInt4 : (11055626505000000000 : Int) * 1099511627776 < ((49330487852 : Int)+1) * 246415359419373977989 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34017351170653867616 rfl
  have hBridge5 : (rdn q11EdgeS003G005082F02AtanRatio) = N3.frac (49330487852) 1099511627776 := root129_rdn_cert (49330487852 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G005082F02AtanDown = N3.frac (12332621963) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (49330487852 : Int) * 274877906944 = (12332621963 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G005082F02AtanRatio) = q11EdgeS003G005082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G005082F02AtanUp_exact : rup q11EdgeS003G005082F02AtanRatio = q11EdgeS003G005082F02AtanUp := by
  have hBridge1 : q11EdgeS003G005082F02AtanRatio = N3.frac (11055626505000000000) (246415359419373977989) := rfl
  have hInt2 : 0 < (246415359419373977989 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((49330487853 : Int)-1) * 246415359419373977989 < (11055626505000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 212398008248720110371 rfl
  have hInt4 : (11055626505000000000 : Int) * 1099511627776 ≤ (49330487853 : Int) * 246415359419373977989 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34017351170653867617 rfl
  have hBridge5 : (rup q11EdgeS003G005082F02AtanRatio) = N3.frac (49330487853) 1099511627776 := root129_rup_cert (49330487853 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G005082F02AtanUp = N3.frac (49330487853) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (49330487853 : Int) * 1099511627776 = (49330487853 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G005082F02AtanRatio) = q11EdgeS003G005082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G005082F02AtanH0 : Rat := ((8527278397250153485172274932972638447564462635328667460840464125390977294830592274457813817650474245192173552951187453 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS003G005082F02AtanH1 : Rat := ((37599024495165611971067956302091692807063052467147170137016773941887736020255971991764677932123 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS003G005082F02AtanH2 : Rat := ((298502751580809751538662597107720427190901654153349516561184946570906253 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS003G005082F02AtanH3 : Rat := ((564306670065015625361038158650886699549263736079 : Rat) / (693 * 2 ^ 152))
def q11EdgeS003G005082F02AtanH4 : Rat := ((829767658904717127850175 : Rat) / (99 * 2 ^ 76))
def q11EdgeS003G005082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G005082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G005082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G005082F02AtanP1 : Rat := ((152093564482269973369 : Rat) / (1 * 2 ^ 76))
def q11EdgeS003G005082F02AtanP2 : Rat := ((23132452356922414352336921445335969210161 : Rat) / (1 * 2 ^ 152))
def q11EdgeS003G005082F02AtanP3 : Rat := ((3518297134180617252464308163909889222925274364046149434202409 : Rat) / (1 * 2 ^ 228))
def q11EdgeS003G005082F02AtanP4 : Rat := ((535110352045285362852699713425295074591727046161524499749982780915466206185645921 : Rat) / (1 * 2 ^ 304))
def q11EdgeS003G005082F02AtanP5 : Rat := ((81386840833929795463656293061608768309672598760217851940327444254929680930644182464323365390733477849 : Rat) / (1 * 2 ^ 380))
def q11EdgeS003G005082F02AtanP6 : Rat := ((12378414724383544279424882292641686608059681387586209867228002195643681260089279796254680503834913439762954477613981403281 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS003G005082F02AtanH6_exact : hsum (-q11EdgeS003G005082F02AtanDown ^ 2) 6 0 = q11EdgeS003G005082F02AtanH6 := by
  have hBridge1 : q11EdgeS003G005082F02AtanDown = N3.frac (12332621963) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12332621963 : Int) * (12332621963 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (152093564482269973369 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G005082F02AtanDown * q11EdgeS003G005082F02AtanDown) = N3.frac (152093564482269973369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082F02AtanDown ^ 2) = (q11EdgeS003G005082F02AtanDown * q11EdgeS003G005082F02AtanDown) := pow_two q11EdgeS003G005082F02AtanDown
  have hBridge8 : (q11EdgeS003G005082F02AtanDown ^ 2) = N3.frac (152093564482269973369) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G005082F02AtanDown ^ 2)) = N3.frac (-152093564482269973369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (152093564482269973369) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G005082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G005082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G005082F02AtanH5_exact : hsum (-q11EdgeS003G005082F02AtanDown ^ 2) 5 1 = q11EdgeS003G005082F02AtanH5 := by
  have hBridge1 : q11EdgeS003G005082F02AtanDown = N3.frac (12332621963) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12332621963 : Int) * (12332621963 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (152093564482269973369 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G005082F02AtanDown * q11EdgeS003G005082F02AtanDown) = N3.frac (152093564482269973369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082F02AtanDown ^ 2) = (q11EdgeS003G005082F02AtanDown * q11EdgeS003G005082F02AtanDown) := pow_two q11EdgeS003G005082F02AtanDown
  have hBridge8 : (q11EdgeS003G005082F02AtanDown ^ 2) = N3.frac (152093564482269973369) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G005082F02AtanDown ^ 2)) = N3.frac (-152093564482269973369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (152093564482269973369) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G005082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G005082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-152093564482269973369 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G005082F02AtanDown ^ 2)) * q11EdgeS003G005082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G005082F02AtanDown ^ 2)) * q11EdgeS003G005082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G005082F02AtanDown ^ 2)) * q11EdgeS003G005082F02AtanH6)) = q11EdgeS003G005082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G005082F02AtanDown ^ 2) 5 0 q11EdgeS003G005082F02AtanH6 q11EdgeS003G005082F02AtanH5 q11EdgeS003G005082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_18935e77ef6b8e63 : q11EdgeS003G005082F02AtanH4 = N3.frac (829767658904717127850175) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G005082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082F02AtanH4_exact : hsum (-q11EdgeS003G005082F02AtanDown ^ 2) 4 2 = q11EdgeS003G005082F02AtanH4 := by
  have hBridge1 : q11EdgeS003G005082F02AtanDown = N3.frac (12332621963) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12332621963 : Int) * (12332621963 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (152093564482269973369 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G005082F02AtanDown * q11EdgeS003G005082F02AtanDown) = N3.frac (152093564482269973369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082F02AtanDown ^ 2) = (q11EdgeS003G005082F02AtanDown * q11EdgeS003G005082F02AtanDown) := pow_two q11EdgeS003G005082F02AtanDown
  have hBridge8 : (q11EdgeS003G005082F02AtanDown ^ 2) = N3.frac (152093564482269973369) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G005082F02AtanDown ^ 2)) = N3.frac (-152093564482269973369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (152093564482269973369) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G005082F02AtanH4 = N3.frac (829767658904717127850175) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_18935e77ef6b8e63
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G005082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-152093564482269973369 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-152093564482269973369 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G005082F02AtanDown ^ 2)) * q11EdgeS003G005082F02AtanH5) = N3.frac (-152093564482269973369) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-152093564482269973369 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (829767658904717127850175 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G005082F02AtanDown ^ 2)) * q11EdgeS003G005082F02AtanH5)) = N3.frac (829767658904717127850175) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (829767658904717127850175 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (829767658904717127850175 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G005082F02AtanDown ^ 2)) * q11EdgeS003G005082F02AtanH5)) = q11EdgeS003G005082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G005082F02AtanDown ^ 2) 4 1 q11EdgeS003G005082F02AtanH5 q11EdgeS003G005082F02AtanH4 q11EdgeS003G005082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_9f2c217eb0aa9537 : q11EdgeS003G005082F02AtanH3 = N3.frac (564306670065015625361038158650886699549263736079) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G005082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082F02AtanH3_exact : hsum (-q11EdgeS003G005082F02AtanDown ^ 2) 3 3 = q11EdgeS003G005082F02AtanH3 := by
  have hBridge1 : q11EdgeS003G005082F02AtanDown = N3.frac (12332621963) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12332621963 : Int) * (12332621963 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (152093564482269973369 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G005082F02AtanDown * q11EdgeS003G005082F02AtanDown) = N3.frac (152093564482269973369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082F02AtanDown ^ 2) = (q11EdgeS003G005082F02AtanDown * q11EdgeS003G005082F02AtanDown) := pow_two q11EdgeS003G005082F02AtanDown
  have hBridge8 : (q11EdgeS003G005082F02AtanDown ^ 2) = N3.frac (152093564482269973369) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G005082F02AtanDown ^ 2)) = N3.frac (-152093564482269973369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (152093564482269973369) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G005082F02AtanH3 = N3.frac (564306670065015625361038158650886699549263736079) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_9f2c217eb0aa9537
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G005082F02AtanH4 = N3.frac (829767658904717127850175) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_18935e77ef6b8e63
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-152093564482269973369 : Int) * (829767658904717127850175 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-126202320934926791149012178730482065471989575 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G005082F02AtanDown ^ 2)) * q11EdgeS003G005082F02AtanH4) = N3.frac (-126202320934926791149012178730482065471989575) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-126202320934926791149012178730482065471989575 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (564306670065015625361038158650886699549263736079 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G005082F02AtanDown ^ 2)) * q11EdgeS003G005082F02AtanH4)) = N3.frac (564306670065015625361038158650886699549263736079) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (564306670065015625361038158650886699549263736079 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (564306670065015625361038158650886699549263736079 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G005082F02AtanDown ^ 2)) * q11EdgeS003G005082F02AtanH4)) = q11EdgeS003G005082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G005082F02AtanDown ^ 2) 3 2 q11EdgeS003G005082F02AtanH4 q11EdgeS003G005082F02AtanH3 q11EdgeS003G005082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_0f436efcbb42f6e2 : q11EdgeS003G005082F02AtanH2 = N3.frac (298502751580809751538662597107720427190901654153349516561184946570906253) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G005082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082F02AtanH2_exact : hsum (-q11EdgeS003G005082F02AtanDown ^ 2) 2 4 = q11EdgeS003G005082F02AtanH2 := by
  have hBridge1 : q11EdgeS003G005082F02AtanDown = N3.frac (12332621963) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12332621963 : Int) * (12332621963 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (152093564482269973369 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G005082F02AtanDown * q11EdgeS003G005082F02AtanDown) = N3.frac (152093564482269973369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082F02AtanDown ^ 2) = (q11EdgeS003G005082F02AtanDown * q11EdgeS003G005082F02AtanDown) := pow_two q11EdgeS003G005082F02AtanDown
  have hBridge8 : (q11EdgeS003G005082F02AtanDown ^ 2) = N3.frac (152093564482269973369) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G005082F02AtanDown ^ 2)) = N3.frac (-152093564482269973369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (152093564482269973369) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G005082F02AtanH2 = N3.frac (298502751580809751538662597107720427190901654153349516561184946570906253) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_0f436efcbb42f6e2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G005082F02AtanH3 = N3.frac (564306670065015625361038158650886699549263736079) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_9f2c217eb0aa9537
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-152093564482269973369 : Int) * (564306670065015625361038158650886699549263736079 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-85827412911308500921053235430647543677400640756070221858376774480151 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G005082F02AtanDown ^ 2)) * q11EdgeS003G005082F02AtanH3) = N3.frac (-85827412911308500921053235430647543677400640756070221858376774480151) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-85827412911308500921053235430647543677400640756070221858376774480151 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298502751580809751538662597107720427190901654153349516561184946570906253 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G005082F02AtanDown ^ 2)) * q11EdgeS003G005082F02AtanH3)) = N3.frac (298502751580809751538662597107720427190901654153349516561184946570906253) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298502751580809751538662597107720427190901654153349516561184946570906253 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298502751580809751538662597107720427190901654153349516561184946570906253 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G005082F02AtanDown ^ 2)) * q11EdgeS003G005082F02AtanH3)) = q11EdgeS003G005082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G005082F02AtanDown ^ 2) 2 3 q11EdgeS003G005082F02AtanH3 q11EdgeS003G005082F02AtanH2 q11EdgeS003G005082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_bad3eb8085e30c25 : q11EdgeS003G005082F02AtanH1 = N3.frac (37599024495165611971067956302091692807063052467147170137016773941887736020255971991764677932123) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G005082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082F02AtanH1_exact : hsum (-q11EdgeS003G005082F02AtanDown ^ 2) 1 5 = q11EdgeS003G005082F02AtanH1 := by
  have hBridge1 : q11EdgeS003G005082F02AtanDown = N3.frac (12332621963) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12332621963 : Int) * (12332621963 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (152093564482269973369 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G005082F02AtanDown * q11EdgeS003G005082F02AtanDown) = N3.frac (152093564482269973369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082F02AtanDown ^ 2) = (q11EdgeS003G005082F02AtanDown * q11EdgeS003G005082F02AtanDown) := pow_two q11EdgeS003G005082F02AtanDown
  have hBridge8 : (q11EdgeS003G005082F02AtanDown ^ 2) = N3.frac (152093564482269973369) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G005082F02AtanDown ^ 2)) = N3.frac (-152093564482269973369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (152093564482269973369) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G005082F02AtanH1 = N3.frac (37599024495165611971067956302091692807063052467147170137016773941887736020255971991764677932123) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_bad3eb8085e30c25
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G005082F02AtanH2 = N3.frac (298502751580809751538662597107720427190901654153349516561184946570906253) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_0f436efcbb42f6e2
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-152093564482269973369 : Int) * (298502751580809751538662597107720427190901654153349516561184946570906253 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-45400347495690903172920019713615609168083447799331774739101562181230399370490338504505576357 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G005082F02AtanDown ^ 2)) * q11EdgeS003G005082F02AtanH2) = N3.frac (-45400347495690903172920019713615609168083447799331774739101562181230399370490338504505576357) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-45400347495690903172920019713615609168083447799331774739101562181230399370490338504505576357 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37599024495165611971067956302091692807063052467147170137016773941887736020255971991764677932123 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G005082F02AtanDown ^ 2)) * q11EdgeS003G005082F02AtanH2)) = N3.frac (37599024495165611971067956302091692807063052467147170137016773941887736020255971991764677932123) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37599024495165611971067956302091692807063052467147170137016773941887736020255971991764677932123 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37599024495165611971067956302091692807063052467147170137016773941887736020255971991764677932123 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G005082F02AtanDown ^ 2)) * q11EdgeS003G005082F02AtanH2)) = q11EdgeS003G005082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G005082F02AtanDown ^ 2) 1 4 q11EdgeS003G005082F02AtanH2 q11EdgeS003G005082F02AtanH1 q11EdgeS003G005082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_deae160d12cc47dc : q11EdgeS003G005082F02AtanH0 = N3.frac (8527278397250153485172274932972638447564462635328667460840464125390977294830592274457813817650474245192173552951187453) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G005082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082F02AtanH0_exact : hsum (-q11EdgeS003G005082F02AtanDown ^ 2) 0 6 = q11EdgeS003G005082F02AtanH0 := by
  have hBridge1 : q11EdgeS003G005082F02AtanDown = N3.frac (12332621963) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12332621963 : Int) * (12332621963 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (152093564482269973369 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G005082F02AtanDown * q11EdgeS003G005082F02AtanDown) = N3.frac (152093564482269973369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082F02AtanDown ^ 2) = (q11EdgeS003G005082F02AtanDown * q11EdgeS003G005082F02AtanDown) := pow_two q11EdgeS003G005082F02AtanDown
  have hBridge8 : (q11EdgeS003G005082F02AtanDown ^ 2) = N3.frac (152093564482269973369) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G005082F02AtanDown ^ 2)) = N3.frac (-152093564482269973369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (152093564482269973369) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G005082F02AtanH0 = N3.frac (8527278397250153485172274932972638447564462635328667460840464125390977294830592274457813817650474245192173552951187453) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_deae160d12cc47dc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G005082F02AtanH1 = N3.frac (37599024495165611971067956302091692807063052467147170137016773941887736020255971991764677932123) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_bad3eb8085e30c25
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-152093564482269973369 : Int) * (37599024495165611971067956302091692807063052467147170137016773941887736020255971991764677932123 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-5718569656525919236904688714712917098118400431505833187088164965986826309272398576588218173040298270011821199632387 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G005082F02AtanDown ^ 2)) * q11EdgeS003G005082F02AtanH1) = N3.frac (-5718569656525919236904688714712917098118400431505833187088164965986826309272398576588218173040298270011821199632387) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-5718569656525919236904688714712917098118400431505833187088164965986826309272398576588218173040298270011821199632387 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8527278397250153485172274932972638447564462635328667460840464125390977294830592274457813817650474245192173552951187453 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G005082F02AtanDown ^ 2)) * q11EdgeS003G005082F02AtanH1)) = N3.frac (8527278397250153485172274932972638447564462635328667460840464125390977294830592274457813817650474245192173552951187453) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8527278397250153485172274932972638447564462635328667460840464125390977294830592274457813817650474245192173552951187453 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8527278397250153485172274932972638447564462635328667460840464125390977294830592274457813817650474245192173552951187453 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G005082F02AtanDown ^ 2)) * q11EdgeS003G005082F02AtanH1)) = q11EdgeS003G005082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G005082F02AtanDown ^ 2) 0 5 q11EdgeS003G005082F02AtanH1 q11EdgeS003G005082F02AtanH0 q11EdgeS003G005082F02AtanH1_exact hBridge33
theorem q11EdgeS003G005082F02AtanP0_exact : (q11EdgeS003G005082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G005082F02AtanP0 := by
  have hBridge1 : q11EdgeS003G005082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G005082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e6a447a755238d82 : q11EdgeS003G005082F02AtanP1 = N3.frac (152093564482269973369) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G005082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082F02AtanP1_exact : (q11EdgeS003G005082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G005082F02AtanP1 := by
  have hBridge1 : q11EdgeS003G005082F02AtanP1 = N3.frac (152093564482269973369) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_e6a447a755238d82
  have hBridge2 : q11EdgeS003G005082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G005082F02AtanDown = N3.frac (12332621963) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12332621963 : Int) * (12332621963 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (152093564482269973369 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G005082F02AtanDown * q11EdgeS003G005082F02AtanDown) = N3.frac (152093564482269973369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082F02AtanDown ^ 2) = (q11EdgeS003G005082F02AtanDown * q11EdgeS003G005082F02AtanDown) := pow_two q11EdgeS003G005082F02AtanDown
  have hBridge10 : (q11EdgeS003G005082F02AtanDown ^ 2) = N3.frac (152093564482269973369) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (152093564482269973369 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (152093564482269973369 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G005082F02AtanP0 * (q11EdgeS003G005082F02AtanDown ^ 2)) = N3.frac (152093564482269973369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (152093564482269973369 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (152093564482269973369 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G005082F02AtanP0 * (q11EdgeS003G005082F02AtanDown ^ 2)) = q11EdgeS003G005082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082F02AtanDown ^ 2) 0 q11EdgeS003G005082F02AtanP0 q11EdgeS003G005082F02AtanP1 q11EdgeS003G005082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_09bbb1eb4062bb84 : q11EdgeS003G005082F02AtanP2 = N3.frac (23132452356922414352336921445335969210161) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G005082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082F02AtanP2_exact : (q11EdgeS003G005082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G005082F02AtanP2 := by
  have hBridge1 : q11EdgeS003G005082F02AtanP2 = N3.frac (23132452356922414352336921445335969210161) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_09bbb1eb4062bb84
  have hBridge2 : q11EdgeS003G005082F02AtanP1 = N3.frac (152093564482269973369) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_e6a447a755238d82
  have hBridge3 : q11EdgeS003G005082F02AtanDown = N3.frac (12332621963) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12332621963 : Int) * (12332621963 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (152093564482269973369 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G005082F02AtanDown * q11EdgeS003G005082F02AtanDown) = N3.frac (152093564482269973369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082F02AtanDown ^ 2) = (q11EdgeS003G005082F02AtanDown * q11EdgeS003G005082F02AtanDown) := pow_two q11EdgeS003G005082F02AtanDown
  have hBridge10 : (q11EdgeS003G005082F02AtanDown ^ 2) = N3.frac (152093564482269973369) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (152093564482269973369 : Int) * (152093564482269973369 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (23132452356922414352336921445335969210161 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G005082F02AtanP1 * (q11EdgeS003G005082F02AtanDown ^ 2)) = N3.frac (23132452356922414352336921445335969210161) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23132452356922414352336921445335969210161 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (23132452356922414352336921445335969210161 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G005082F02AtanP1 * (q11EdgeS003G005082F02AtanDown ^ 2)) = q11EdgeS003G005082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082F02AtanDown ^ 2) 1 q11EdgeS003G005082F02AtanP1 q11EdgeS003G005082F02AtanP2 q11EdgeS003G005082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d747185e81c5adb5 : q11EdgeS003G005082F02AtanP3 = N3.frac (3518297134180617252464308163909889222925274364046149434202409) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G005082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082F02AtanP3_exact : (q11EdgeS003G005082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G005082F02AtanP3 := by
  have hBridge1 : q11EdgeS003G005082F02AtanP3 = N3.frac (3518297134180617252464308163909889222925274364046149434202409) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_d747185e81c5adb5
  have hBridge2 : q11EdgeS003G005082F02AtanP2 = N3.frac (23132452356922414352336921445335969210161) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_09bbb1eb4062bb84
  have hBridge3 : q11EdgeS003G005082F02AtanDown = N3.frac (12332621963) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12332621963 : Int) * (12332621963 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (152093564482269973369 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G005082F02AtanDown * q11EdgeS003G005082F02AtanDown) = N3.frac (152093564482269973369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082F02AtanDown ^ 2) = (q11EdgeS003G005082F02AtanDown * q11EdgeS003G005082F02AtanDown) := pow_two q11EdgeS003G005082F02AtanDown
  have hBridge10 : (q11EdgeS003G005082F02AtanDown ^ 2) = N3.frac (152093564482269973369) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (23132452356922414352336921445335969210161 : Int) * (152093564482269973369 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (3518297134180617252464308163909889222925274364046149434202409 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G005082F02AtanP2 * (q11EdgeS003G005082F02AtanDown ^ 2)) = N3.frac (3518297134180617252464308163909889222925274364046149434202409) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3518297134180617252464308163909889222925274364046149434202409 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (3518297134180617252464308163909889222925274364046149434202409 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G005082F02AtanP2 * (q11EdgeS003G005082F02AtanDown ^ 2)) = q11EdgeS003G005082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082F02AtanDown ^ 2) 2 q11EdgeS003G005082F02AtanP2 q11EdgeS003G005082F02AtanP3 q11EdgeS003G005082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e75bde57fb0fefea : q11EdgeS003G005082F02AtanP4 = N3.frac (535110352045285362852699713425295074591727046161524499749982780915466206185645921) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G005082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082F02AtanP4_exact : (q11EdgeS003G005082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G005082F02AtanP4 := by
  have hBridge1 : q11EdgeS003G005082F02AtanP4 = N3.frac (535110352045285362852699713425295074591727046161524499749982780915466206185645921) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_e75bde57fb0fefea
  have hBridge2 : q11EdgeS003G005082F02AtanP3 = N3.frac (3518297134180617252464308163909889222925274364046149434202409) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_d747185e81c5adb5
  have hBridge3 : q11EdgeS003G005082F02AtanDown = N3.frac (12332621963) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12332621963 : Int) * (12332621963 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (152093564482269973369 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G005082F02AtanDown * q11EdgeS003G005082F02AtanDown) = N3.frac (152093564482269973369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082F02AtanDown ^ 2) = (q11EdgeS003G005082F02AtanDown * q11EdgeS003G005082F02AtanDown) := pow_two q11EdgeS003G005082F02AtanDown
  have hBridge10 : (q11EdgeS003G005082F02AtanDown ^ 2) = N3.frac (152093564482269973369) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3518297134180617252464308163909889222925274364046149434202409 : Int) * (152093564482269973369 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (535110352045285362852699713425295074591727046161524499749982780915466206185645921 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G005082F02AtanP3 * (q11EdgeS003G005082F02AtanDown ^ 2)) = N3.frac (535110352045285362852699713425295074591727046161524499749982780915466206185645921) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (535110352045285362852699713425295074591727046161524499749982780915466206185645921 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (535110352045285362852699713425295074591727046161524499749982780915466206185645921 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G005082F02AtanP3 * (q11EdgeS003G005082F02AtanDown ^ 2)) = q11EdgeS003G005082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082F02AtanDown ^ 2) 3 q11EdgeS003G005082F02AtanP3 q11EdgeS003G005082F02AtanP4 q11EdgeS003G005082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_005136ff98481ec7 : q11EdgeS003G005082F02AtanP5 = N3.frac (81386840833929795463656293061608768309672598760217851940327444254929680930644182464323365390733477849) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G005082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082F02AtanP5_exact : (q11EdgeS003G005082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G005082F02AtanP5 := by
  have hBridge1 : q11EdgeS003G005082F02AtanP5 = N3.frac (81386840833929795463656293061608768309672598760217851940327444254929680930644182464323365390733477849) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_005136ff98481ec7
  have hBridge2 : q11EdgeS003G005082F02AtanP4 = N3.frac (535110352045285362852699713425295074591727046161524499749982780915466206185645921) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_e75bde57fb0fefea
  have hBridge3 : q11EdgeS003G005082F02AtanDown = N3.frac (12332621963) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12332621963 : Int) * (12332621963 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (152093564482269973369 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G005082F02AtanDown * q11EdgeS003G005082F02AtanDown) = N3.frac (152093564482269973369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082F02AtanDown ^ 2) = (q11EdgeS003G005082F02AtanDown * q11EdgeS003G005082F02AtanDown) := pow_two q11EdgeS003G005082F02AtanDown
  have hBridge10 : (q11EdgeS003G005082F02AtanDown ^ 2) = N3.frac (152093564482269973369) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (535110352045285362852699713425295074591727046161524499749982780915466206185645921 : Int) * (152093564482269973369 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (81386840833929795463656293061608768309672598760217851940327444254929680930644182464323365390733477849 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G005082F02AtanP4 * (q11EdgeS003G005082F02AtanDown ^ 2)) = N3.frac (81386840833929795463656293061608768309672598760217851940327444254929680930644182464323365390733477849) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (81386840833929795463656293061608768309672598760217851940327444254929680930644182464323365390733477849 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (81386840833929795463656293061608768309672598760217851940327444254929680930644182464323365390733477849 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G005082F02AtanP4 * (q11EdgeS003G005082F02AtanDown ^ 2)) = q11EdgeS003G005082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082F02AtanDown ^ 2) 4 q11EdgeS003G005082F02AtanP4 q11EdgeS003G005082F02AtanP5 q11EdgeS003G005082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_98ff5ad56f1e73aa : q11EdgeS003G005082F02AtanP6 = N3.frac (12378414724383544279424882292641686608059681387586209867228002195643681260089279796254680503834913439762954477613981403281) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS003G005082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082F02AtanP6_exact : (q11EdgeS003G005082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G005082F02AtanP6 := by
  have hBridge1 : q11EdgeS003G005082F02AtanP6 = N3.frac (12378414724383544279424882292641686608059681387586209867228002195643681260089279796254680503834913439762954477613981403281) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_98ff5ad56f1e73aa
  have hBridge2 : q11EdgeS003G005082F02AtanP5 = N3.frac (81386840833929795463656293061608768309672598760217851940327444254929680930644182464323365390733477849) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_005136ff98481ec7
  have hBridge3 : q11EdgeS003G005082F02AtanDown = N3.frac (12332621963) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12332621963 : Int) * (12332621963 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (152093564482269973369 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G005082F02AtanDown * q11EdgeS003G005082F02AtanDown) = N3.frac (152093564482269973369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082F02AtanDown ^ 2) = (q11EdgeS003G005082F02AtanDown * q11EdgeS003G005082F02AtanDown) := pow_two q11EdgeS003G005082F02AtanDown
  have hBridge10 : (q11EdgeS003G005082F02AtanDown ^ 2) = N3.frac (152093564482269973369) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (81386840833929795463656293061608768309672598760217851940327444254929680930644182464323365390733477849 : Int) * (152093564482269973369 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (12378414724383544279424882292641686608059681387586209867228002195643681260089279796254680503834913439762954477613981403281 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G005082F02AtanP5 * (q11EdgeS003G005082F02AtanDown ^ 2)) = N3.frac (12378414724383544279424882292641686608059681387586209867228002195643681260089279796254680503834913439762954477613981403281) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12378414724383544279424882292641686608059681387586209867228002195643681260089279796254680503834913439762954477613981403281 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (12378414724383544279424882292641686608059681387586209867228002195643681260089279796254680503834913439762954477613981403281 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G005082F02AtanP5 * (q11EdgeS003G005082F02AtanDown ^ 2)) = q11EdgeS003G005082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082F02AtanDown ^ 2) 5 q11EdgeS003G005082F02AtanP5 q11EdgeS003G005082F02AtanP6 q11EdgeS003G005082F02AtanP5_exact hBridge19
def q11EdgeS003G005082F02AtanSeries : QI := ⟨((103297279507186604753366718788292680882440827439339401172064246624534548769846365250295553367341168742785197436200360907078911838442396947921511154706157 : Rat) / (45045 * 2 ^ 494)), ((103297279509281994632786121409511287928117902681830843612766712616781942271268627121001786934855350177135372951460721314398899514915680887803980338174227 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS003G005082F02AtanShifted : QI := ⟨((103297279507186604753366718788292680882440827439339401172064246624534548769846365250295553367341168742785197436200360907078911838442396947921511154706157 : Rat) / (45045 * 2 ^ 494)), ((103297279509281994632786121409511287928117902681830843612766712616781942271268627121001786934855350177135372951460721314398899514915680887803980338174227 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS003G005082F02AtanPositive : QI := ⟨((67056031196120656026372723134888786715833777894879010792869554060474672089959926721555574272027054757931859609808041089767444904340123348609084778470694694946661352313 : Rat) / (859165191650390625 * 2 ^ 494)), ((67056031196160622416809638045986491902319143960675460077203424181811812426980800464286385713751399976596862116636577132297620251884948392628762710836679467882300947591 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS003G005082F02AtanValue : QI := ⟨((838905699101 : Rat) / 549755813888), ((419452849551 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_12cec104e2207a1d : q11EdgeS003G005082F02AtanSeries.lo = N3.frac (103297279507186604753366718788292680882440827439339401172064246624534548769846365250295553367341168742785197436200360907078911838442396947921511154706157) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G005082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_60b6026e159b6923 : q11EdgeS003G005082F02AtanSeries.hi = N3.frac (103297279509281994632786121409511287928117902681830843612766712616781942271268627121001786934855350177135372951460721314398899514915680887803980338174227) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G005082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082F02AtanSeries_exact : atser q11EdgeS003G005082F02AtanRatio = q11EdgeS003G005082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G005082F02AtanRatio q11EdgeS003G005082F02AtanDown q11EdgeS003G005082F02AtanUp q11EdgeS003G005082F02AtanH0 q11EdgeS003G005082F02AtanP6 q11EdgeS003G005082F02AtanSeries
    q11EdgeS003G005082F02AtanDown_exact q11EdgeS003G005082F02AtanUp_exact q11EdgeS003G005082F02AtanH0_exact q11EdgeS003G005082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G005082F02AtanDown = N3.frac (12332621963) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G005082F02AtanUp = N3.frac (49330487853) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G005082F02AtanH0 = N3.frac (8527278397250153485172274932972638447564462635328667460840464125390977294830592274457813817650474245192173552951187453) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_deae160d12cc47dc
  have hBridge7 : q11EdgeS003G005082F02AtanP6 = N3.frac (12378414724383544279424882292641686608059681387586209867228002195643681260089279796254680503834913439762954477613981403281) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_98ff5ad56f1e73aa
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (12332621963 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12332621963 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G005082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (12332621963 : Int) * (8527278397250153485172274932972638447564462635328667460840464125390977294830592274457813817650474245192173552951187453 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (105163700846542681676356592677052713796491715754747184051084550311910352548262088648276558604521115733622846714833557849797830239 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G005082F02AtanDown * q11EdgeS003G005082F02AtanH0) = N3.frac (105163700846542681676356592677052713796491715754747184051084550311910352548262088648276558604521115733622846714833557849797830239) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (12332621963 : Int) * (12378414724383544279424882292641686608059681387586209867228002195643681260089279796254680503834913439762954477613981403281 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (152658309297055089816218312370922657551919799495328007364503373806607486430348567356142637923142359213424489904391378889976820860603 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G005082F02AtanDown * q11EdgeS003G005082F02AtanP6) = N3.frac (152658309297055089816218312370922657551919799495328007364503373806607486430348567356142637923142359213424489904391378889976820860603) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (152658309297055089816218312370922657551919799495328007364503373806607486430348567356142637923142359213424489904391378889976820860603 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (152658309297055089816218312370922657551919799495328007364503373806607486430348567356142637923142359213424489904391378889976820860603 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G005082F02AtanDown * q11EdgeS003G005082F02AtanP6) / (13 : Rat)) = N3.frac (152658309297055089816218312370922657551919799495328007364503373806607486430348567356142637923142359213424489904391378889976820860603) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((105163700846542681676356592677052713796491715754747184051084550311910352548262088648276558604521115733622846714833557849797830239 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (152658309297055089816218312370922657551919799495328007364503373806607486430348567356142637923142359213424489904391378889976820860603 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (103297279507186604753366718788292680882440827439339401172064246624534548769846365250295553367341168742785197436200360907078911838442396947921511154706157 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G005082F02AtanDown * q11EdgeS003G005082F02AtanH0) - ((q11EdgeS003G005082F02AtanDown * q11EdgeS003G005082F02AtanP6) / (13 : Rat))) = N3.frac (103297279507186604753366718788292680882440827439339401172064246624534548769846365250295553367341168742785197436200360907078911838442396947921511154706157) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((105163700846542681676356592677052713796491715754747184051084550311910352548262088648276558604521115733622846714833557849797830239 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (152658309297055089816218312370922657551919799495328007364503373806607486430348567356142637923142359213424489904391378889976820860603 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (103297279507186605811288802216884453308833732169833418006868457127157639805854745730085434329656740520853678243576910256110626875874652655460879718684947 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G005082F02AtanDown * q11EdgeS003G005082F02AtanH0) + ((q11EdgeS003G005082F02AtanDown * q11EdgeS003G005082F02AtanP6) / (13 : Rat))) = N3.frac (103297279507186605811288802216884453308833732169833418006868457127157639805854745730085434329656740520853678243576910256110626875874652655460879718684947) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((49330487853 : Int) * 274877906944 - (12332621963 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS003G005082F02AtanUp - q11EdgeS003G005082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((103297279507186605811288802216884453308833732169833418006868457127157639805854745730085434329656740520853678243576910256110626875874652655460879718684947 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (103297279509281994632786121409511287928117902681830843612766712616781942271268627121001786934855350177135372951460721314398899514915680887803980338174227 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G005082F02AtanDown * q11EdgeS003G005082F02AtanH0) + ((q11EdgeS003G005082F02AtanDown * q11EdgeS003G005082F02AtanP6) / (13 : Rat))) + (q11EdgeS003G005082F02AtanUp - q11EdgeS003G005082F02AtanDown)) = N3.frac (103297279509281994632786121409511287928117902681830843612766712616781942271268627121001786934855350177135372951460721314398899514915680887803980338174227) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G005082F02AtanSeries.lo = N3.frac (103297279507186604753366718788292680882440827439339401172064246624534548769846365250295553367341168742785197436200360907078911838442396947921511154706157) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_12cec104e2207a1d
  have hBridge52 : q11EdgeS003G005082F02AtanSeries.hi = N3.frac (103297279509281994632786121409511287928117902681830843612766712616781942271268627121001786934855350177135372951460721314398899514915680887803980338174227) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_60b6026e159b6923
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (103297279507186604753366718788292680882440827439339401172064246624534548769846365250295553367341168742785197436200360907078911838442396947921511154706157 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (103297279507186604753366718788292680882440827439339401172064246624534548769846365250295553367341168742785197436200360907078911838442396947921511154706157 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G005082F02AtanDown * q11EdgeS003G005082F02AtanH0) - ((q11EdgeS003G005082F02AtanDown * q11EdgeS003G005082F02AtanP6) / (13 : Rat))) = q11EdgeS003G005082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (103297279509281994632786121409511287928117902681830843612766712616781942271268627121001786934855350177135372951460721314398899514915680887803980338174227 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (103297279509281994632786121409511287928117902681830843612766712616781942271268627121001786934855350177135372951460721314398899514915680887803980338174227 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G005082F02AtanDown * q11EdgeS003G005082F02AtanH0) + ((q11EdgeS003G005082F02AtanDown * q11EdgeS003G005082F02AtanP6) / (13 : Rat))) + (q11EdgeS003G005082F02AtanUp - q11EdgeS003G005082F02AtanDown)) = q11EdgeS003G005082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_bd65457875e05654 : q11EdgeS003G005082F02AtanShifted.lo = N3.frac (103297279507186604753366718788292680882440827439339401172064246624534548769846365250295553367341168742785197436200360907078911838442396947921511154706157) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G005082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1c8fed79c4bef684 : q11EdgeS003G005082F02AtanShifted.hi = N3.frac (103297279509281994632786121409511287928117902681830843612766712616781942271268627121001786934855350177135372951460721314398899514915680887803980338174227) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G005082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082F02AtanShifted_exact : atanS q11EdgeS003G005082F02AtanReduced = q11EdgeS003G005082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G005082F02AtanReduced q11EdgeS003G005082F02AtanRatio q11EdgeS003G005082F02AtanIndex q11EdgeS003G005082F02AtanSeries q11EdgeS003G005082F02AtanShifted
    q11EdgeS003G005082F02AtanIndex_exact q11EdgeS003G005082F02AtanRatio_exact q11EdgeS003G005082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G005082F02AtanSeries.lo = N3.frac (103297279507186604753366718788292680882440827439339401172064246624534548769846365250295553367341168742785197436200360907078911838442396947921511154706157) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_12cec104e2207a1d
  have hBridge5 : q11EdgeS003G005082F02AtanSeries.hi = N3.frac (103297279509281994632786121409511287928117902681830843612766712616781942271268627121001786934855350177135372951460721314398899514915680887803980338174227) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_60b6026e159b6923
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (103297279507186604753366718788292680882440827439339401172064246624534548769846365250295553367341168742785197436200360907078911838442396947921511154706157 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (103297279507186604753366718788292680882440827439339401172064246624534548769846365250295553367341168742785197436200360907078911838442396947921511154706157 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G005082F02AtanSeries.lo) = N3.frac (103297279507186604753366718788292680882440827439339401172064246624534548769846365250295553367341168742785197436200360907078911838442396947921511154706157) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (103297279509281994632786121409511287928117902681830843612766712616781942271268627121001786934855350177135372951460721314398899514915680887803980338174227 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (103297279509281994632786121409511287928117902681830843612766712616781942271268627121001786934855350177135372951460721314398899514915680887803980338174227 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G005082F02AtanSeries.hi) = N3.frac (103297279509281994632786121409511287928117902681830843612766712616781942271268627121001786934855350177135372951460721314398899514915680887803980338174227) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G005082F02AtanShifted.lo = N3.frac (103297279507186604753366718788292680882440827439339401172064246624534548769846365250295553367341168742785197436200360907078911838442396947921511154706157) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_bd65457875e05654
  have hBridge17 : q11EdgeS003G005082F02AtanShifted.hi = N3.frac (103297279509281994632786121409511287928117902681830843612766712616781942271268627121001786934855350177135372951460721314398899514915680887803980338174227) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1c8fed79c4bef684
  have hInt18 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (103297279507186604753366718788292680882440827439339401172064246624534548769846365250295553367341168742785197436200360907078911838442396947921511154706157 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (103297279507186604753366718788292680882440827439339401172064246624534548769846365250295553367341168742785197436200360907078911838442396947921511154706157 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G005082F02AtanSeries.lo) = q11EdgeS003G005082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (103297279509281994632786121409511287928117902681830843612766712616781942271268627121001786934855350177135372951460721314398899514915680887803980338174227 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (103297279509281994632786121409511287928117902681830843612766712616781942271268627121001786934855350177135372951460721314398899514915680887803980338174227 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G005082F02AtanSeries.hi) = q11EdgeS003G005082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G005082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_06ad81b300bea25e : q11EdgeS003G005082F02AtanPositive.lo = N3.frac (67056031196120656026372723134888786715833777894879010792869554060474672089959926721555574272027054757931859609808041089767444904340123348609084778470694694946661352313) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G005082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b5c9cc4cb4d1f21d : q11EdgeS003G005082F02AtanPositive.hi = N3.frac (67056031196160622416809638045986491902319143960675460077203424181811812426980800464286385713751399976596862116636577132297620251884948392628762710836679467882300947591) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G005082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082F02AtanPositive_exact : atanP q11EdgeS003G005082F02AtanMagnitude = q11EdgeS003G005082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G005082F02AtanMagnitude q11EdgeS003G005082F02AtanReduced q11EdgeS003G005082F02AtanShifted q11EdgeS003G005082F02AtanPositive
    q11EdgeS003G005082F02AtanReduced_exact q11EdgeS003G005082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G005082F02AtanMagnitude = N3.frac (246415359419373977989) (11055626505000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (11055626505000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11055626504999999999 rfl
  have hInt7 : (1 : Int) * 11055626505000000000 < (246415359419373977989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 235359732914373977988 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G005082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G005082F02AtanShifted.lo = N3.frac (103297279507186604753366718788292680882440827439339401172064246624534548769846365250295553367341168742785197436200360907078911838442396947921511154706157) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_bd65457875e05654
  have hBridge24 : q11EdgeS003G005082F02AtanShifted.hi = N3.frac (103297279509281994632786121409511287928117902681830843612766712616781942271268627121001786934855350177135372951460721314398899514915680887803980338174227) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1c8fed79c4bef684
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (103297279509281994632786121409511287928117902681830843612766712616781942271268627121001786934855350177135372951460721314398899514915680887803980338174227 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (67056031196120656026372723134888786715833777894879010792869554060474672089959926721555574272027054757931859609808041089767444904340123348609084778470694694946661352313 : Int) * 100000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G005082F02AtanShifted.hi) = N3.frac (67056031196120656026372723134888786715833777894879010792869554060474672089959926721555574272027054757931859609808041089767444904340123348609084778470694694946661352313) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (103297279507186604753366718788292680882440827439339401172064246624534548769846365250295553367341168742785197436200360907078911838442396947921511154706157 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (67056031196160622416809638045986491902319143960675460077203424181811812426980800464286385713751399976596862116636577132297620251884948392628762710836679467882300947591 : Int) * 200000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G005082F02AtanShifted.lo) = N3.frac (67056031196160622416809638045986491902319143960675460077203424181811812426980800464286385713751399976596862116636577132297620251884948392628762710836679467882300947591) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G005082F02AtanPositive.lo = N3.frac (67056031196120656026372723134888786715833777894879010792869554060474672089959926721555574272027054757931859609808041089767444904340123348609084778470694694946661352313) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_06ad81b300bea25e
  have hBridge46 : q11EdgeS003G005082F02AtanPositive.hi = N3.frac (67056031196160622416809638045986491902319143960675460077203424181811812426980800464286385713751399976596862116636577132297620251884948392628762710836679467882300947591) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b5c9cc4cb4d1f21d
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (67056031196120656026372723134888786715833777894879010792869554060474672089959926721555574272027054757931859609808041089767444904340123348609084778470694694946661352313 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (67056031196120656026372723134888786715833777894879010792869554060474672089959926721555574272027054757931859609808041089767444904340123348609084778470694694946661352313 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G005082F02AtanShifted.hi) = q11EdgeS003G005082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (67056031196160622416809638045986491902319143960675460077203424181811812426980800464286385713751399976596862116636577132297620251884948392628762710836679467882300947591 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (67056031196160622416809638045986491902319143960675460077203424181811812426980800464286385713751399976596862116636577132297620251884948392628762710836679467882300947591 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G005082F02AtanShifted.lo) = q11EdgeS003G005082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G005082F02AtanValue_exact : atanI q11EdgeS003G005082F02AtanArgument = q11EdgeS003G005082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G005082F02AtanArgument q11EdgeS003G005082F02AtanMagnitude q11EdgeS003G005082F02AtanPositive q11EdgeS003G005082F02AtanValue
    q11EdgeS003G005082F02AtanMagnitude_exact q11EdgeS003G005082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G005082F02AtanArgument = N3.frac (246415359419373977989) (11055626505000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (11055626505000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11055626504999999999 rfl
  have hInt7 : (0 : Int) * 11055626505000000000 ≤ (246415359419373977989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 246415359419373977989 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G005082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G005082F02AtanPositive.lo = N3.frac (67056031196120656026372723134888786715833777894879010792869554060474672089959926721555574272027054757931859609808041089767444904340123348609084778470694694946661352313) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_06ad81b300bea25e
  have hBridge10 : q11EdgeS003G005082F02AtanPositive.hi = N3.frac (67056031196160622416809638045986491902319143960675460077203424181811812426980800464286385713751399976596862116636577132297620251884948392628762710836679467882300947591) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b5c9cc4cb4d1f21d
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1677811398202 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (67056031196120656026372723134888786715833777894879010792869554060474672089959926721555574272027054757931859609808041089767444904340123348609084778470694694946661352313 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 40108889726172578717153191357099075717638281924994720088339879442501327541099950628525169023739952494915876781112886806882078871251553263755943423131384978296052645888 rfl
  have hInt13 : (67056031196120656026372723134888786715833777894879010792869554060474672089959926721555574272027054757931859609808041089767444904340123348609084778470694694946661352313 : Int) * 1099511627776 < ((1677811398202 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3834598851634880677404323397911291858125969117612662877425972196975194326130156358449577355164733705363624504000788608219625523896428239875881882468615021703947354111 rfl
  have hBridge14 : (rdn q11EdgeS003G005082F02AtanPositive.lo) = N3.frac (1677811398202) 1099511627776 := root129_rdn_cert (1677811398202 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1677811398204 : Int)-1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) < (67056031196160622416809638045986491902319143960675460077203424181811812426980800464286385713751399976596862116636577132297620251884948392628762710836679467882300947591 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 40108912153988593063239833172771187548961101381351130083743829445794929033601779321210598306954830220800594945437473369497483751310509351114070781226226466087675887615 rfl
  have hInt17 : (67056031196160622416809638045986491902319143960675460077203424181811812426980800464286385713751399976596862116636577132297620251884948392628762710836679467882300947591 : Int) * 1099511627776 ≤ (1677811398204 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3834576423818866331317681582239180026803149661256252882022022193681592833628327665764148071949855979478906339676202045604220643837472152517754524373773533912324112384 rfl
  have hBridge18 : (rup q11EdgeS003G005082F02AtanPositive.hi) = N3.frac (1677811398204) 1099511627776 := root129_rup_cert (1677811398204 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G005082F02AtanValue.lo = N3.frac (838905699101) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G005082F02AtanValue.hi = N3.frac (419452849551) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1677811398202 : Int) * 549755813888 = (838905699101 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G005082F02AtanPositive.lo) = q11EdgeS003G005082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1677811398204 : Int) * 274877906944 = (419452849551 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G005082F02AtanPositive.hi) = q11EdgeS003G005082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G005082F02 : EV := ⟨⟨((1758738061901 : Rat) / 549755813888), ((879369030987 : Rat) / 274877906944)⟩, ⟨((218077302335 : Rat) / 137438953472), ((3489236837419 : Rat) / 2199023255552)⟩, ⟨((838905699101 : Rat) / 549755813888), ((419452849551 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS003G005082F02AtU_exact : edge q11EdgeS003G005082F02U q11EdgeS003G005082Y = q11EdgeS003G005082F02 := by
  refine q11Edge082_exact q11EdgeS003G005082F02U q11EdgeS003G005082Y q11EdgeS003G005082F02LogArgument q11EdgeS003G005082F02AtanArgument q11EdgeS003G005082F02LogValue q11EdgeS003G005082F02AtanValue q11EdgeS003G005082F02
    q11EdgeS003G005082F02LogArgument_exact q11EdgeS003G005082F02AtanArgument_exact q11EdgeS003G005082F02LogValue_exact q11EdgeS003G005082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G005082F02U = N3.frac (246415359419373977989) (50466150063568805000) := rfl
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
  have hInt18 : (0 : Int) * 50466150063568805000 ≤ (246415359419373977989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 246415359419373977989 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G005082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (10093230012713761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10093230012713760 rfl
  have hInt22 : (0 : Int) * 10093230012713761 ≤ (2211125301000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2211125301000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G005082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G005082F02LogValue.lo = N3.frac (218077302335) (68719476736) := rfl
  have hBridge25 : q11EdgeS003G005082F02LogValue.hi = N3.frac (3489236837419) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (218077302335 : Int) * (137438953472 : Int) = (218077302335 : Int) * 2 * 68719476736 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082F02LogValue.lo) = N3.frac (218077302335) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3489236837419 : Int) * (2199023255552 : Int) = (3489236837419 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082F02LogValue.hi) = N3.frac (3489236837419) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G005082F02AtanValue.lo = N3.frac (838905699101) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G005082F02AtanValue.hi = N3.frac (419452849551) (274877906944) := rfl
  have hInt38 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((218077302335 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (80638348863 : Int) * 137438953472 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082F02LogValue.lo) - (1 : Rat)) = N3.frac (80638348863) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (50466150063568805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6936014850497802832665640960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (246415359419373977989 : Int) * (80638348863 : Int) * (6936014850497802832665640960000 : Int) = (19870527718061011958141065176507 : Int) * 50466150063568805000 * 137438953472 := rfl
  have hBridge47 : (q11EdgeS003G005082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082F02LogValue.lo) - (1 : Rat))) = N3.frac (19870527718061011958141065176507) (6936014850497802832665640960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (10093230012713761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (86700185631222535408320512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2211125301000000 : Int) * (838905699101 : Int) * (86700185631222535408320512 : Int) = (28983212756801782100015625 : Int) * 10093230012713761 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G005082Y * q11EdgeS003G005082F02AtanValue.lo) = N3.frac (28983212756801782100015625) (86700185631222535408320512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (6936014850497802832665640960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (86700185631222535408320512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (6936014850497802832665640960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((19870527718061011958141065176507 : Int) * 86700185631222535408320512 + (28983212756801782100015625 : Int) * 6936014850497802832665640960000) * (6936014850497802832665640960000 : Int) = (22189184738605154526142315176507 : Int) * 6936014850497802832665640960000 * 86700185631222535408320512 := rfl
  have hBridge57 : ((q11EdgeS003G005082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G005082Y * q11EdgeS003G005082F02AtanValue.lo)) = N3.frac (22189184738605154526142315176507) (6936014850497802832665640960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3489236837419 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1290213581867 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082F02LogValue.hi) - (1 : Rat)) = N3.frac (1290213581867) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (50466150063568805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (110976237607964845322650255360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (246415359419373977989 : Int) * (1290213581867 : Int) * (110976237607964845322650255360000 : Int) = (317928443503514697536000107525463 : Int) * 50466150063568805000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G005082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082F02LogValue.hi) - (1 : Rat))) = N3.frac (317928443503514697536000107525463) (110976237607964845322650255360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (10093230012713761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (43350092815611267704160256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2211125301000000 : Int) * (419452849551 : Int) * (43350092815611267704160256 : Int) = (14491606378418165466421875 : Int) * 10093230012713761 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS003G005082Y * q11EdgeS003G005082F02AtanValue.hi) = N3.frac (14491606378418165466421875) (43350092815611267704160256) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (110976237607964845322650255360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (43350092815611267704160256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (110976237607964845322650255360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((317928443503514697536000107525463 : Int) * 43350092815611267704160256 + (14491606378418165466421875 : Int) * 110976237607964845322650255360000) * (110976237607964845322650255360000 : Int) = (355026955832265201130040107525463 : Int) * 110976237607964845322650255360000 * 43350092815611267704160256 := rfl
  have hBridge77 : ((q11EdgeS003G005082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G005082Y * q11EdgeS003G005082F02AtanValue.hi)) = N3.frac (355026955832265201130040107525463) (110976237607964845322650255360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (6936014850497802832665640960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3517476123802 : Int) * 6936014850497802832665640960000 ≤ (22189184738605154526142315176507 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4010482820356514465798193938432 rfl
  have hInt80 : (22189184738605154526142315176507 : Int) * 1099511627776 < ((3517476123802 : Int)+1) * 6936014850497802832665640960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2925532030141288366867447021567 rfl
  have hBridge81 : (rdn ((q11EdgeS003G005082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G005082Y * q11EdgeS003G005082F02AtanValue.lo))) = N3.frac (3517476123802) 1099511627776 := root129_rdn_cert (3517476123802 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (110976237607964845322650255360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3517476123948 : Int)-1) * 110976237607964845322650255360000 < (355026955832265201130040107525463 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6493055257220448285329392140287 rfl
  have hInt84 : (355026955832265201130040107525463 : Int) * 1099511627776 ≤ (3517476123948 : Int) * 110976237607964845322650255360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 104483182350744397037320863219712 rfl
  have hBridge85 : (rup ((q11EdgeS003G005082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G005082Y * q11EdgeS003G005082F02AtanValue.hi))) = N3.frac (3517476123948) 1099511627776 := root129_rup_cert (3517476123948 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G005082F02.g.lo = N3.frac (1758738061901) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3517476123802 : Int) * 549755813888 = (1758738061901 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G005082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G005082Y * q11EdgeS003G005082F02AtanValue.lo))) = q11EdgeS003G005082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G005082F02.g.hi = N3.frac (879369030987) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3517476123948 : Int) * 274877906944 = (879369030987 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G005082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G005082Y * q11EdgeS003G005082F02AtanValue.hi))) = q11EdgeS003G005082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G005082F02.l.lo = N3.frac (218077302335) (137438953472) := rfl
  have hInt97 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (218077302335 : Int) * 137438953472 = (218077302335 : Int) * 137438953472 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082F02LogValue.lo) = q11EdgeS003G005082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G005082F02.l.hi = N3.frac (3489236837419) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3489236837419 : Int) * 2199023255552 = (3489236837419 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082F02LogValue.hi) = q11EdgeS003G005082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G005082F02.a.lo = N3.frac (838905699101) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (838905699101 : Int) * 549755813888 = (838905699101 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G005082F02AtanValue.lo = q11EdgeS003G005082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G005082F02.a.hi = N3.frac (419452849551) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (419452849551 : Int) * 274877906944 = (419452849551 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS003G005082F02AtanValue.hi = q11EdgeS003G005082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G005082F02_exact : edge (q11EdgeS003G005082X + frequencyEdge 2) q11EdgeS003G005082Y = q11EdgeS003G005082F02 := by
  rw [q11EdgeS003G005082F02U_exact]
  exact q11EdgeS003G005082F02AtU_exact

end Li2Lean.P0.Q11Data
end
