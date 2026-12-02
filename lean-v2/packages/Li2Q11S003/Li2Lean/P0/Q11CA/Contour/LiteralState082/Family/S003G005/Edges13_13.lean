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
def q11EdgeS003G005082F04U : Rat := ((347347659546511587989 : Rat) / 50466150063568805000)
def q11EdgeS003G005082F04LogArgument : Rat := ((120772623469857381222403251308258489064121 : Rat) / 2546832302238645700942492969128025000000)
def q11EdgeS003G005082F04AtanArgument : Rat := ((347347659546511587989 : Rat) / 11055626505000000000)
theorem q11EdgeS003G005082F04U_exact : q11EdgeS003G005082X + frequencyEdge 4 = q11EdgeS003G005082F04U := by
  have hBridge1 : q11EdgeS003G005082X = N3.frac (120249984260451965489) (50466150063568805000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (50466150063568805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (50466150063568805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((120249984260451965489 : Int) * 2 + (9 : Int) * 50466150063568805000) * (50466150063568805000 : Int) = (347347659546511587989 : Int) * 50466150063568805000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G005082X + frequencyEdge 4) = N3.frac (347347659546511587989) (50466150063568805000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G005082F04U = N3.frac (347347659546511587989) (50466150063568805000) := rfl
  have hInt9 : (50466150063568805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (50466150063568805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (347347659546511587989 : Int) * 50466150063568805000 = (347347659546511587989 : Int) * 50466150063568805000 := rfl
  have hBridge12 : (q11EdgeS003G005082X + frequencyEdge 4) = q11EdgeS003G005082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G005082F04LogArgument_exact : q11EdgeS003G005082F04U ^ 2 + q11EdgeS003G005082Y ^ 2 = q11EdgeS003G005082F04LogArgument := by
  have hBridge1 : q11EdgeS003G005082F04U = N3.frac (347347659546511587989) (50466150063568805000) := rfl
  have hInt2 : (50466150063568805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (50466150063568805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2546832302238645700942492969128025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (347347659546511587989 : Int) * (347347659546511587989 : Int) * (2546832302238645700942492969128025000000 : Int) = (120650396592439322707378251308258489064121 : Int) * 50466150063568805000 * 50466150063568805000 := rfl
  have hBridge6 : (q11EdgeS003G005082F04U * q11EdgeS003G005082F04U) = N3.frac (120650396592439322707378251308258489064121) (2546832302238645700942492969128025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082F04U ^ 2) = (q11EdgeS003G005082F04U * q11EdgeS003G005082F04U) := pow_two q11EdgeS003G005082F04U
  have hBridge8 : (q11EdgeS003G005082F04U ^ 2) = N3.frac (120650396592439322707378251308258489064121) (2546832302238645700942492969128025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((120650396592439322707378251308258489064121 : Int) * 101873292089545828037699718765121 + (4889075096722340601000000000000 : Int) * 2546832302238645700942492969128025000000) * (2546832302238645700942492969128025000000 : Int) = (120772623469857381222403251308258489064121 : Int) * 2546832302238645700942492969128025000000 * 101873292089545828037699718765121 := rfl
  have hBridge21 : ((q11EdgeS003G005082F04U ^ 2) + (q11EdgeS003G005082Y ^ 2)) = N3.frac (120772623469857381222403251308258489064121) (2546832302238645700942492969128025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G005082F04LogArgument = N3.frac (120772623469857381222403251308258489064121) (2546832302238645700942492969128025000000) := rfl
  have hInt23 : (2546832302238645700942492969128025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2546832302238645700942492969128025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (120772623469857381222403251308258489064121 : Int) * 2546832302238645700942492969128025000000 = (120772623469857381222403251308258489064121 : Int) * 2546832302238645700942492969128025000000 := rfl
  have hBridge26 : ((q11EdgeS003G005082F04U ^ 2) + (q11EdgeS003G005082Y ^ 2)) = q11EdgeS003G005082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G005082F04AtanArgument_exact : q11EdgeS003G005082F04U / q11EdgeS003G005082Y = q11EdgeS003G005082F04AtanArgument := by
  have hBridge1 : q11EdgeS003G005082F04U = N3.frac (347347659546511587989) (50466150063568805000) := rfl
  have hBridge2 : q11EdgeS003G005082Y = N3.frac (2211125301000000) (10093230012713761) := rfl
  have hInt3 : (50466150063568805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (10093230012713761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11055626505000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2211125301000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (347347659546511587989 : Int) * 10093230012713761 * (11055626505000000000 : Int) = (347347659546511587989 : Int) * 50466150063568805000 * (2211125301000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G005082F04U / q11EdgeS003G005082Y) = N3.frac (347347659546511587989) (11055626505000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G005082F04AtanArgument = N3.frac (347347659546511587989) (11055626505000000000) := rfl
  have hInt10 : (11055626505000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (11055626505000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (347347659546511587989 : Int) * 11055626505000000000 = (347347659546511587989 : Int) * 11055626505000000000 := rfl
  have hBridge13 : (q11EdgeS003G005082F04U / q11EdgeS003G005082Y) = q11EdgeS003G005082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G005082F04LogK : Int := 6
def q11EdgeS003G005082F04LogDown : Rat := ((203670444889 : Rat) / 274877906944)
def q11EdgeS003G005082F04LogUp : Rat := ((814681779557 : Rat) / 1099511627776)
def q11EdgeS003G005082F04LogY : Rat := ((-71207462055 : Rat) / 478548351833)
theorem q11EdgeS003G005082F04LogK_exact : logRed q11EdgeS003G005082F04LogArgument = q11EdgeS003G005082F04LogK := by
  have hBridge1 : q11EdgeS003G005082F04LogArgument = N3.frac (120772623469857381222403251308258489064121) (2546832302238645700942492969128025000000) := rfl
  have hInt2 : (2546832302238645700942492969128025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (367272062157780495288490190426651942281 : Int) * 120772623469857381222403251308258489064121 + (-17416305908712851351460083161140302742024 : Int) * 2546832302238645700942492969128025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G005082F04LogArgument.num = (120772623469857381222403251308258489064121 : Int) ∧ q11EdgeS003G005082F04LogArgument.den = (2546832302238645700942492969128025000000 : Nat) := N3.canonical hInt2 (367272062157780495288490190426651942281) (-17416305908712851351460083161140302742024) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 120772623469857381222403251308258489064121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (120772623469857381222403251308258489064121 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 120772623469857381222403251308258489064121 = 136 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 130 ≤ 2546832302238645700942492969128025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (2546832302238645700942492969128025000000 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 2546832302238645700942492969128025000000 = 130 := N3.log2 hInt8 hInt9
  have hBridge11 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt12 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt13 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge14 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (6 : Int) = (64 : Rat) := hBridge14
  have hBridge16 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge15.trans hBridge11
  have hInt17 : (2546832302238645700942492969128025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (162997267343273324860319550024193600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (120772623469857381222403251308258489064121 : Int) * 1 * (162997267343273324860319550024193600000000 : Int) = (120772623469857381222403251308258489064121 : Int) * 2546832302238645700942492969128025000000 * (64 : Int) := rfl
  have hBridge22 : (q11EdgeS003G005082F04LogArgument / pow2z (6 : Int)) = N3.frac (120772623469857381222403251308258489064121) (162997267343273324860319550024193600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (162997267343273324860319550024193600000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 162997267343273324860319550024193599999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (120772623469857381222403251308258489064121 : Int) * 3 ≤ (4 : Int) * 162997267343273324860319550024193600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 289671198963521155774068446171998932807637 rfl
  have hBridge42 : (q11EdgeS003G005082F04LogArgument / pow2z (6 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (162997267343273324860319550024193600000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 162997267343273324860319550024193599999999 rfl
  have hInt45 : (2 : Int) * 162997267343273324860319550024193600000000 ≤ (120772623469857381222403251308258489064121 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36323335723025493946570653876388267192363 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G005082F04LogArgument / pow2z (6 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (136 : Int) - 130 = 6 := rfl
  have he : (Nat.log2 q11EdgeS003G005082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G005082F04LogArgument.den : Int) = 6 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 120772623469857381222403251308258489064121 : Int) - (Nat.log2 2546832302238645700942492969128025000000 : Int)) = 6
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G005082F04LogArgument (6) he hBridge42 hBridge46
theorem q11EdgeS003G005082F04LogDown_exact : rdn (q11EdgeS003G005082F04LogArgument / pow2z q11EdgeS003G005082F04LogK) = q11EdgeS003G005082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G005082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS003G005082F04LogK]
  have hBridge8 : pow2z q11EdgeS003G005082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082F04LogArgument = N3.frac (120772623469857381222403251308258489064121) (2546832302238645700942492969128025000000) := rfl
  have hInt10 : (2546832302238645700942492969128025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (162997267343273324860319550024193600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (120772623469857381222403251308258489064121 : Int) * 1 * (162997267343273324860319550024193600000000 : Int) = (120772623469857381222403251308258489064121 : Int) * 2546832302238645700942492969128025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS003G005082F04LogArgument / pow2z q11EdgeS003G005082F04LogK) = N3.frac (120772623469857381222403251308258489064121) (162997267343273324860319550024193600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (162997267343273324860319550024193600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (814681779556 : Int) * 162997267343273324860319550024193600000000 ≤ (120772623469857381222403251308258489064121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 137833875103149380090887960795933948624896 rfl
  have hInt18 : (120772623469857381222403251308258489064121 : Int) * 1099511627776 < ((814681779556 : Int)+1) * 162997267343273324860319550024193600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25163392240123944769431589228259651375103 rfl
  have hBridge19 : (rdn (q11EdgeS003G005082F04LogArgument / pow2z q11EdgeS003G005082F04LogK)) = N3.frac (814681779556) 1099511627776 := root129_rdn_cert (814681779556 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G005082F04LogDown = N3.frac (203670444889) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (814681779556 : Int) * 274877906944 = (203670444889 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G005082F04LogArgument / pow2z q11EdgeS003G005082F04LogK)) = q11EdgeS003G005082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G005082F04LogUp_exact : rup (q11EdgeS003G005082F04LogArgument / pow2z q11EdgeS003G005082F04LogK) = q11EdgeS003G005082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G005082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS003G005082F04LogK]
  have hBridge8 : pow2z q11EdgeS003G005082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082F04LogArgument = N3.frac (120772623469857381222403251308258489064121) (2546832302238645700942492969128025000000) := rfl
  have hInt10 : (2546832302238645700942492969128025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (162997267343273324860319550024193600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (120772623469857381222403251308258489064121 : Int) * 1 * (162997267343273324860319550024193600000000 : Int) = (120772623469857381222403251308258489064121 : Int) * 2546832302238645700942492969128025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS003G005082F04LogArgument / pow2z q11EdgeS003G005082F04LogK) = N3.frac (120772623469857381222403251308258489064121) (162997267343273324860319550024193600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (162997267343273324860319550024193600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((814681779557 : Int)-1) * 162997267343273324860319550024193600000000 < (120772623469857381222403251308258489064121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137833875103149380090887960795933948624895 rfl
  have hInt18 : (120772623469857381222403251308258489064121 : Int) * 1099511627776 ≤ (814681779557 : Int) * 162997267343273324860319550024193600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25163392240123944769431589228259651375104 rfl
  have hBridge19 : (rup (q11EdgeS003G005082F04LogArgument / pow2z q11EdgeS003G005082F04LogK)) = N3.frac (814681779557) 1099511627776 := root129_rup_cert (814681779557 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G005082F04LogUp = N3.frac (814681779557) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (814681779557 : Int) * 1099511627776 = (814681779557 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G005082F04LogArgument / pow2z q11EdgeS003G005082F04LogK)) = q11EdgeS003G005082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G005082F04LogY_exact : logCoordinate q11EdgeS003G005082F04LogDown = q11EdgeS003G005082F04LogY := by
  have hBridge1 : q11EdgeS003G005082F04LogDown = N3.frac (203670444889) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((203670444889 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-71207462055 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS003G005082F04LogDown - (1 : Rat)) = N3.frac (-71207462055) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((203670444889 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (478548351833 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS003G005082F04LogDown + (1 : Rat)) = N3.frac (478548351833) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (478548351833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (478548351833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-71207462055 : Int) * 274877906944 * (478548351833 : Int) = (-71207462055 : Int) * 274877906944 * (478548351833 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G005082F04LogDown - (1 : Rat)) / (q11EdgeS003G005082F04LogDown + (1 : Rat))) = N3.frac (-71207462055) (478548351833) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G005082F04LogDown = ((q11EdgeS003G005082F04LogDown - (1 : Rat)) / (q11EdgeS003G005082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G005082F04LogDown = N3.frac (-71207462055) (478548351833) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G005082F04LogY = N3.frac (-71207462055) (478548351833) := rfl
  have hInt23 : (478548351833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (478548351833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-71207462055 : Int) * 478548351833 = (-71207462055 : Int) * 478548351833 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G005082F04LogDown = q11EdgeS003G005082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G005082F04LogH0 : Rat := ((48863593656672803351041556583823439248076977281995940133695708233425177698416059562701843597464858186818539821157251548 : Rat) / 48500807947776352743269496024615296598740647387344684944542285143896068986833507528081677445131829296531626769356320573)
def q11EdgeS003G005082F04LogH1 : Rat := ((214644819521513684260275999646643431622917199369509531077192643231912355798635169185023343720877 : Rat) / 635358110867674946040925445324405582453186048535962830641958262152663919526520763883559611186471)
def q11EdgeS003G005082F04LogH2 : Rat := ((939677569677514428565690244613024746855132833478946406021110515450696288 : Rat) / 4623977140522946893453231167344456495439091094357537345740114356890762065)
def q11EdgeS003G005082F04LogH3 : Rat := ((587008531240293658133443405721810696280039103831 : Rat) / 4038257649730098257637288961258987033236461708717)
def q11EdgeS003G005082F04LogH4 : Rat := ((2564728299333716682466004 : Rat) / 22671843979165994691529011)
def q11EdgeS003G005082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G005082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G005082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G005082F04LogP1 : Rat := ((5070502652314264823025 : Rat) / 229008525042080754459889)
def q11EdgeS003G005082F04LogP2 : Rat := ((25709997147125994341255908703590934570150625 : Rat) / 52444904541949328021263493003363467964109892321)
def q11EdgeS003G005082F04LogP3 : Rat := ((130362608725494536188889883591259655266076786336640240613218140625 : Rat) / 12010330235124537385592808226868718169971665180149447651273024303612369)
def q11EdgeS003G005082F04LogP4 : Rat := ((661003953305226767917470988906459303285268177754587835343385671582977853939235187890625 : Rat) / 2750468012414177255588421841231192997632840036952220046069083385942268049898358285210214767041)
def q11EdgeS003G005082F04LogP5 : Rat := ((3351622298424366782591217620410341245372284779062154629247286166376297184640505973921840393863799888681640625 : Rat) / 629880622698394191471032415904094761022605810225255648630419287583065830997837760104956849936777003851060087913718449)
def q11EdgeS003G005082F04LogP6 : Rat := ((16994409753716384181010453739478482269282670218890668296764310520449510980697596947678388915948124298917466940743987991582275390625 : Rat) / 144248032356746625480161825651846502223121974205115012931755422176758426885347247178254160659319957945563519831978940993553457048182609792161)
theorem q11EdgeS003G005082F04LogH6_exact : hsum (q11EdgeS003G005082F04LogY ^ 2) 6 0 = q11EdgeS003G005082F04LogH6 := by
  have hBridge1 : q11EdgeS003G005082F04LogY = N3.frac (-71207462055) (478548351833) := rfl
  have hInt2 : (478548351833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (478548351833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (229008525042080754459889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-71207462055 : Int) * (-71207462055 : Int) * (229008525042080754459889 : Int) = (5070502652314264823025 : Int) * 478548351833 * 478548351833 := rfl
  have hBridge6 : (q11EdgeS003G005082F04LogY * q11EdgeS003G005082F04LogY) = N3.frac (5070502652314264823025) (229008525042080754459889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082F04LogY ^ 2) = (q11EdgeS003G005082F04LogY * q11EdgeS003G005082F04LogY) := pow_two q11EdgeS003G005082F04LogY
  have hBridge8 : (q11EdgeS003G005082F04LogY ^ 2) = N3.frac (5070502652314264823025) (229008525042080754459889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G005082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G005082F04LogH5_exact : hsum (q11EdgeS003G005082F04LogY ^ 2) 5 1 = q11EdgeS003G005082F04LogH5 := by
  have hBridge1 : q11EdgeS003G005082F04LogY = N3.frac (-71207462055) (478548351833) := rfl
  have hInt2 : (478548351833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (478548351833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (229008525042080754459889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-71207462055 : Int) * (-71207462055 : Int) * (229008525042080754459889 : Int) = (5070502652314264823025 : Int) * 478548351833 * 478548351833 := rfl
  have hBridge6 : (q11EdgeS003G005082F04LogY * q11EdgeS003G005082F04LogY) = N3.frac (5070502652314264823025) (229008525042080754459889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082F04LogY ^ 2) = (q11EdgeS003G005082F04LogY * q11EdgeS003G005082F04LogY) := pow_two q11EdgeS003G005082F04LogY
  have hBridge8 : (q11EdgeS003G005082F04LogY ^ 2) = N3.frac (5070502652314264823025) (229008525042080754459889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G005082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (229008525042080754459889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5070502652314264823025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 229008525042080754459889 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G005082F04LogY ^ 2) * q11EdgeS003G005082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G005082F04LogY ^ 2) * q11EdgeS003G005082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G005082F04LogY ^ 2) * q11EdgeS003G005082F04LogH6)) = q11EdgeS003G005082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G005082F04LogY ^ 2) 5 0 q11EdgeS003G005082F04LogH6 q11EdgeS003G005082F04LogH5 q11EdgeS003G005082F04LogH6_exact hBridge32
theorem q11EdgeS003G005082F04LogH4_exact : hsum (q11EdgeS003G005082F04LogY ^ 2) 4 2 = q11EdgeS003G005082F04LogH4 := by
  have hBridge1 : q11EdgeS003G005082F04LogY = N3.frac (-71207462055) (478548351833) := rfl
  have hInt2 : (478548351833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (478548351833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (229008525042080754459889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-71207462055 : Int) * (-71207462055 : Int) * (229008525042080754459889 : Int) = (5070502652314264823025 : Int) * 478548351833 * 478548351833 := rfl
  have hBridge6 : (q11EdgeS003G005082F04LogY * q11EdgeS003G005082F04LogY) = N3.frac (5070502652314264823025) (229008525042080754459889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082F04LogY ^ 2) = (q11EdgeS003G005082F04LogY * q11EdgeS003G005082F04LogY) := pow_two q11EdgeS003G005082F04LogY
  have hBridge8 : (q11EdgeS003G005082F04LogY ^ 2) = N3.frac (5070502652314264823025) (229008525042080754459889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082F04LogH4 = N3.frac (2564728299333716682466004) (22671843979165994691529011) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G005082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (229008525042080754459889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2519093775462888299058779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5070502652314264823025 : Int) * (1 : Int) * (2519093775462888299058779 : Int) = (5070502652314264823025 : Int) * 229008525042080754459889 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G005082F04LogY ^ 2) * q11EdgeS003G005082F04LogH5) = N3.frac (5070502652314264823025) (2519093775462888299058779) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2519093775462888299058779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22671843979165994691529011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2519093775462888299058779 + (5070502652314264823025 : Int) * 9) * (22671843979165994691529011 : Int) = (2564728299333716682466004 : Int) * 9 * 2519093775462888299058779 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G005082F04LogY ^ 2) * q11EdgeS003G005082F04LogH5)) = N3.frac (2564728299333716682466004) (22671843979165994691529011) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22671843979165994691529011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22671843979165994691529011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2564728299333716682466004 : Int) * 22671843979165994691529011 = (2564728299333716682466004 : Int) * 22671843979165994691529011 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G005082F04LogY ^ 2) * q11EdgeS003G005082F04LogH5)) = q11EdgeS003G005082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G005082F04LogY ^ 2) 4 1 q11EdgeS003G005082F04LogH5 q11EdgeS003G005082F04LogH4 q11EdgeS003G005082F04LogH5_exact hBridge32
theorem q11EdgeS003G005082F04LogH3_exact : hsum (q11EdgeS003G005082F04LogY ^ 2) 3 3 = q11EdgeS003G005082F04LogH3 := by
  have hBridge1 : q11EdgeS003G005082F04LogY = N3.frac (-71207462055) (478548351833) := rfl
  have hInt2 : (478548351833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (478548351833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (229008525042080754459889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-71207462055 : Int) * (-71207462055 : Int) * (229008525042080754459889 : Int) = (5070502652314264823025 : Int) * 478548351833 * 478548351833 := rfl
  have hBridge6 : (q11EdgeS003G005082F04LogY * q11EdgeS003G005082F04LogY) = N3.frac (5070502652314264823025) (229008525042080754459889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082F04LogY ^ 2) = (q11EdgeS003G005082F04LogY * q11EdgeS003G005082F04LogY) := pow_two q11EdgeS003G005082F04LogY
  have hBridge8 : (q11EdgeS003G005082F04LogY ^ 2) = N3.frac (5070502652314264823025) (229008525042080754459889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082F04LogH3 = N3.frac (587008531240293658133443405721810696280039103831) (4038257649730098257637288961258987033236461708717) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G005082F04LogH4 = N3.frac (2564728299333716682466004) (22671843979165994691529011) := rfl
  have hInt19 : (229008525042080754459889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22671843979165994691529011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (576893949961442608233898423036998147605208815531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5070502652314264823025 : Int) * (2564728299333716682466004 : Int) * (576893949961442608233898423036998147605208815531 : Int) = (1444940182693007128506426097830364096404326900 : Int) * 229008525042080754459889 * 22671843979165994691529011 := rfl
  have hBridge23 : ((q11EdgeS003G005082F04LogY ^ 2) * q11EdgeS003G005082F04LogH4) = N3.frac (1444940182693007128506426097830364096404326900) (576893949961442608233898423036998147605208815531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (576893949961442608233898423036998147605208815531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4038257649730098257637288961258987033236461708717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 576893949961442608233898423036998147605208815531 + (1444940182693007128506426097830364096404326900 : Int) * 7) * (4038257649730098257637288961258987033236461708717 : Int) = (587008531240293658133443405721810696280039103831 : Int) * 7 * 576893949961442608233898423036998147605208815531 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G005082F04LogY ^ 2) * q11EdgeS003G005082F04LogH4)) = N3.frac (587008531240293658133443405721810696280039103831) (4038257649730098257637288961258987033236461708717) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4038257649730098257637288961258987033236461708717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4038257649730098257637288961258987033236461708717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (587008531240293658133443405721810696280039103831 : Int) * 4038257649730098257637288961258987033236461708717 = (587008531240293658133443405721810696280039103831 : Int) * 4038257649730098257637288961258987033236461708717 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G005082F04LogY ^ 2) * q11EdgeS003G005082F04LogH4)) = q11EdgeS003G005082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G005082F04LogY ^ 2) 3 2 q11EdgeS003G005082F04LogH4 q11EdgeS003G005082F04LogH3 q11EdgeS003G005082F04LogH4_exact hBridge32
theorem q11EdgeS003G005082F04LogH2_exact : hsum (q11EdgeS003G005082F04LogY ^ 2) 2 4 = q11EdgeS003G005082F04LogH2 := by
  have hBridge1 : q11EdgeS003G005082F04LogY = N3.frac (-71207462055) (478548351833) := rfl
  have hInt2 : (478548351833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (478548351833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (229008525042080754459889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-71207462055 : Int) * (-71207462055 : Int) * (229008525042080754459889 : Int) = (5070502652314264823025 : Int) * 478548351833 * 478548351833 := rfl
  have hBridge6 : (q11EdgeS003G005082F04LogY * q11EdgeS003G005082F04LogY) = N3.frac (5070502652314264823025) (229008525042080754459889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082F04LogY ^ 2) = (q11EdgeS003G005082F04LogY * q11EdgeS003G005082F04LogY) := pow_two q11EdgeS003G005082F04LogY
  have hBridge8 : (q11EdgeS003G005082F04LogY ^ 2) = N3.frac (5070502652314264823025) (229008525042080754459889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082F04LogH2 = N3.frac (939677569677514428565690244613024746855132833478946406021110515450696288) (4623977140522946893453231167344456495439091094357537345740114356890762065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G005082F04LogH3 = N3.frac (587008531240293658133443405721810696280039103831) (4038257649730098257637288961258987033236461708717) := rfl
  have hInt19 : (229008525042080754459889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4038257649730098257637288961258987033236461708717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (924795428104589378690646233468891299087818218871507469148022871378152413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5070502652314264823025 : Int) * (587008531240293658133443405721810696280039103831 : Int) * (924795428104589378690646233468891299087818218871507469148022871378152413 : Int) = (2976428314585009975008802228826689553462922921487787374617528814508775 : Int) * 229008525042080754459889 * 4038257649730098257637288961258987033236461708717 := rfl
  have hBridge23 : ((q11EdgeS003G005082F04LogY ^ 2) * q11EdgeS003G005082F04LogH3) = N3.frac (2976428314585009975008802228826689553462922921487787374617528814508775) (924795428104589378690646233468891299087818218871507469148022871378152413) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (924795428104589378690646233468891299087818218871507469148022871378152413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4623977140522946893453231167344456495439091094357537345740114356890762065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 924795428104589378690646233468891299087818218871507469148022871378152413 + (2976428314585009975008802228826689553462922921487787374617528814508775 : Int) * 5) * (4623977140522946893453231167344456495439091094357537345740114356890762065 : Int) = (939677569677514428565690244613024746855132833478946406021110515450696288 : Int) * 5 * 924795428104589378690646233468891299087818218871507469148022871378152413 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G005082F04LogY ^ 2) * q11EdgeS003G005082F04LogH3)) = N3.frac (939677569677514428565690244613024746855132833478946406021110515450696288) (4623977140522946893453231167344456495439091094357537345740114356890762065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4623977140522946893453231167344456495439091094357537345740114356890762065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4623977140522946893453231167344456495439091094357537345740114356890762065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (939677569677514428565690244613024746855132833478946406021110515450696288 : Int) * 4623977140522946893453231167344456495439091094357537345740114356890762065 = (939677569677514428565690244613024746855132833478946406021110515450696288 : Int) * 4623977140522946893453231167344456495439091094357537345740114356890762065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G005082F04LogY ^ 2) * q11EdgeS003G005082F04LogH3)) = q11EdgeS003G005082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G005082F04LogY ^ 2) 2 3 q11EdgeS003G005082F04LogH3 q11EdgeS003G005082F04LogH2 q11EdgeS003G005082F04LogH3_exact hBridge32
theorem q11EdgeS003G005082F04LogH1_exact : hsum (q11EdgeS003G005082F04LogY ^ 2) 1 5 = q11EdgeS003G005082F04LogH1 := by
  have hBridge1 : q11EdgeS003G005082F04LogY = N3.frac (-71207462055) (478548351833) := rfl
  have hInt2 : (478548351833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (478548351833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (229008525042080754459889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-71207462055 : Int) * (-71207462055 : Int) * (229008525042080754459889 : Int) = (5070502652314264823025 : Int) * 478548351833 * 478548351833 := rfl
  have hBridge6 : (q11EdgeS003G005082F04LogY * q11EdgeS003G005082F04LogY) = N3.frac (5070502652314264823025) (229008525042080754459889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082F04LogY ^ 2) = (q11EdgeS003G005082F04LogY * q11EdgeS003G005082F04LogY) := pow_two q11EdgeS003G005082F04LogY
  have hBridge8 : (q11EdgeS003G005082F04LogY ^ 2) = N3.frac (5070502652314264823025) (229008525042080754459889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082F04LogH1 = N3.frac (214644819521513684260275999646643431622917199369509531077192643231912355798635169185023343720877) (635358110867674946040925445324405582453186048535962830641958262152663919526520763883559611186471) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G005082F04LogH2 = N3.frac (939677569677514428565690244613024746855132833478946406021110515450696288) (4623977140522946893453231167344456495439091094357537345740114356890762065) := rfl
  have hInt19 : (229008525042080754459889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4623977140522946893453231167344456495439091094357537345740114356890762065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (211786036955891648680308481774801860817728682845320943547319420717554639842173587961186537062157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5070502652314264823025 : Int) * (939677569677514428565690244613024746855132833478946406021110515450696288 : Int) * (211786036955891648680308481774801860817728682845320943547319420717554639842173587961186537062157 : Int) = (952927521874011859989172623947190268396172174729529176624407504785905318820527074612268886240 : Int) * 229008525042080754459889 * 4623977140522946893453231167344456495439091094357537345740114356890762065 := rfl
  have hBridge23 : ((q11EdgeS003G005082F04LogY ^ 2) * q11EdgeS003G005082F04LogH2) = N3.frac (952927521874011859989172623947190268396172174729529176624407504785905318820527074612268886240) (211786036955891648680308481774801860817728682845320943547319420717554639842173587961186537062157) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (211786036955891648680308481774801860817728682845320943547319420717554639842173587961186537062157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (635358110867674946040925445324405582453186048535962830641958262152663919526520763883559611186471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 211786036955891648680308481774801860817728682845320943547319420717554639842173587961186537062157 + (952927521874011859989172623947190268396172174729529176624407504785905318820527074612268886240 : Int) * 3) * (635358110867674946040925445324405582453186048535962830641958262152663919526520763883559611186471 : Int) = (214644819521513684260275999646643431622917199369509531077192643231912355798635169185023343720877 : Int) * 3 * 211786036955891648680308481774801860817728682845320943547319420717554639842173587961186537062157 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G005082F04LogY ^ 2) * q11EdgeS003G005082F04LogH2)) = N3.frac (214644819521513684260275999646643431622917199369509531077192643231912355798635169185023343720877) (635358110867674946040925445324405582453186048535962830641958262152663919526520763883559611186471) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (635358110867674946040925445324405582453186048535962830641958262152663919526520763883559611186471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (635358110867674946040925445324405582453186048535962830641958262152663919526520763883559611186471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (214644819521513684260275999646643431622917199369509531077192643231912355798635169185023343720877 : Int) * 635358110867674946040925445324405582453186048535962830641958262152663919526520763883559611186471 = (214644819521513684260275999646643431622917199369509531077192643231912355798635169185023343720877 : Int) * 635358110867674946040925445324405582453186048535962830641958262152663919526520763883559611186471 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G005082F04LogY ^ 2) * q11EdgeS003G005082F04LogH2)) = q11EdgeS003G005082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G005082F04LogY ^ 2) 1 4 q11EdgeS003G005082F04LogH2 q11EdgeS003G005082F04LogH1 q11EdgeS003G005082F04LogH2_exact hBridge32
theorem q11EdgeS003G005082F04LogH0_exact : hsum (q11EdgeS003G005082F04LogY ^ 2) 0 6 = q11EdgeS003G005082F04LogH0 := by
  have hBridge1 : q11EdgeS003G005082F04LogY = N3.frac (-71207462055) (478548351833) := rfl
  have hInt2 : (478548351833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (478548351833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (229008525042080754459889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-71207462055 : Int) * (-71207462055 : Int) * (229008525042080754459889 : Int) = (5070502652314264823025 : Int) * 478548351833 * 478548351833 := rfl
  have hBridge6 : (q11EdgeS003G005082F04LogY * q11EdgeS003G005082F04LogY) = N3.frac (5070502652314264823025) (229008525042080754459889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082F04LogY ^ 2) = (q11EdgeS003G005082F04LogY * q11EdgeS003G005082F04LogY) := pow_two q11EdgeS003G005082F04LogY
  have hBridge8 : (q11EdgeS003G005082F04LogY ^ 2) = N3.frac (5070502652314264823025) (229008525042080754459889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082F04LogH0 = N3.frac (48863593656672803351041556583823439248076977281995940133695708233425177698416059562701843597464858186818539821157251548) (48500807947776352743269496024615296598740647387344684944542285143896068986833507528081677445131829296531626769356320573) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G005082F04LogH1 = N3.frac (214644819521513684260275999646643431622917199369509531077192643231912355798635169185023343720877) (635358110867674946040925445324405582453186048535962830641958262152663919526520763883559611186471) := rfl
  have hInt19 : (229008525042080754459889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (635358110867674946040925445324405582453186048535962830641958262152663919526520763883559611186471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (48500807947776352743269496024615296598740647387344684944542285143896068986833507528081677445131829296531626769356320573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5070502652314264823025 : Int) * (214644819521513684260275999646643431622917199369509531077192643231912355798635169185023343720877 : Int) * (48500807947776352743269496024615296598740647387344684944542285143896068986833507528081677445131829296531626769356320573 : Int) = (362785708896450607772060559208142649336329894651255189153423089529108711582552034620166152333028890286913051800930975 : Int) * 229008525042080754459889 * 635358110867674946040925445324405582453186048535962830641958262152663919526520763883559611186471 := rfl
  have hBridge23 : ((q11EdgeS003G005082F04LogY ^ 2) * q11EdgeS003G005082F04LogH1) = N3.frac (362785708896450607772060559208142649336329894651255189153423089529108711582552034620166152333028890286913051800930975) (48500807947776352743269496024615296598740647387344684944542285143896068986833507528081677445131829296531626769356320573) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48500807947776352743269496024615296598740647387344684944542285143896068986833507528081677445131829296531626769356320573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (48500807947776352743269496024615296598740647387344684944542285143896068986833507528081677445131829296531626769356320573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 48500807947776352743269496024615296598740647387344684944542285143896068986833507528081677445131829296531626769356320573 + (362785708896450607772060559208142649336329894651255189153423089529108711582552034620166152333028890286913051800930975 : Int) * 1) * (48500807947776352743269496024615296598740647387344684944542285143896068986833507528081677445131829296531626769356320573 : Int) = (48863593656672803351041556583823439248076977281995940133695708233425177698416059562701843597464858186818539821157251548 : Int) * 1 * 48500807947776352743269496024615296598740647387344684944542285143896068986833507528081677445131829296531626769356320573 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G005082F04LogY ^ 2) * q11EdgeS003G005082F04LogH1)) = N3.frac (48863593656672803351041556583823439248076977281995940133695708233425177698416059562701843597464858186818539821157251548) (48500807947776352743269496024615296598740647387344684944542285143896068986833507528081677445131829296531626769356320573) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (48500807947776352743269496024615296598740647387344684944542285143896068986833507528081677445131829296531626769356320573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (48500807947776352743269496024615296598740647387344684944542285143896068986833507528081677445131829296531626769356320573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (48863593656672803351041556583823439248076977281995940133695708233425177698416059562701843597464858186818539821157251548 : Int) * 48500807947776352743269496024615296598740647387344684944542285143896068986833507528081677445131829296531626769356320573 = (48863593656672803351041556583823439248076977281995940133695708233425177698416059562701843597464858186818539821157251548 : Int) * 48500807947776352743269496024615296598740647387344684944542285143896068986833507528081677445131829296531626769356320573 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G005082F04LogY ^ 2) * q11EdgeS003G005082F04LogH1)) = q11EdgeS003G005082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G005082F04LogY ^ 2) 0 5 q11EdgeS003G005082F04LogH1 q11EdgeS003G005082F04LogH0 q11EdgeS003G005082F04LogH1_exact hBridge32
theorem q11EdgeS003G005082F04LogP0_exact : (q11EdgeS003G005082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G005082F04LogP0 := by
  have hBridge1 : q11EdgeS003G005082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G005082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G005082F04LogP1_exact : (q11EdgeS003G005082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G005082F04LogP1 := by
  have hBridge1 : q11EdgeS003G005082F04LogP1 = N3.frac (5070502652314264823025) (229008525042080754459889) := rfl
  have hBridge2 : q11EdgeS003G005082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G005082F04LogY = N3.frac (-71207462055) (478548351833) := rfl
  have hInt4 : (478548351833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (478548351833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (229008525042080754459889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-71207462055 : Int) * (-71207462055 : Int) * (229008525042080754459889 : Int) = (5070502652314264823025 : Int) * 478548351833 * 478548351833 := rfl
  have hBridge8 : (q11EdgeS003G005082F04LogY * q11EdgeS003G005082F04LogY) = N3.frac (5070502652314264823025) (229008525042080754459889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082F04LogY ^ 2) = (q11EdgeS003G005082F04LogY * q11EdgeS003G005082F04LogY) := pow_two q11EdgeS003G005082F04LogY
  have hBridge10 : (q11EdgeS003G005082F04LogY ^ 2) = N3.frac (5070502652314264823025) (229008525042080754459889) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (229008525042080754459889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (229008525042080754459889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (5070502652314264823025 : Int) * (229008525042080754459889 : Int) = (5070502652314264823025 : Int) * 1 * 229008525042080754459889 := rfl
  have hBridge15 : (q11EdgeS003G005082F04LogP0 * (q11EdgeS003G005082F04LogY ^ 2)) = N3.frac (5070502652314264823025) (229008525042080754459889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (229008525042080754459889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (229008525042080754459889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5070502652314264823025 : Int) * 229008525042080754459889 = (5070502652314264823025 : Int) * 229008525042080754459889 := rfl
  have hBridge19 : (q11EdgeS003G005082F04LogP0 * (q11EdgeS003G005082F04LogY ^ 2)) = q11EdgeS003G005082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082F04LogY ^ 2) 0 q11EdgeS003G005082F04LogP0 q11EdgeS003G005082F04LogP1 q11EdgeS003G005082F04LogP0_exact hBridge19
theorem q11EdgeS003G005082F04LogP2_exact : (q11EdgeS003G005082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G005082F04LogP2 := by
  have hBridge1 : q11EdgeS003G005082F04LogP2 = N3.frac (25709997147125994341255908703590934570150625) (52444904541949328021263493003363467964109892321) := rfl
  have hBridge2 : q11EdgeS003G005082F04LogP1 = N3.frac (5070502652314264823025) (229008525042080754459889) := rfl
  have hBridge3 : q11EdgeS003G005082F04LogY = N3.frac (-71207462055) (478548351833) := rfl
  have hInt4 : (478548351833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (478548351833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (229008525042080754459889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-71207462055 : Int) * (-71207462055 : Int) * (229008525042080754459889 : Int) = (5070502652314264823025 : Int) * 478548351833 * 478548351833 := rfl
  have hBridge8 : (q11EdgeS003G005082F04LogY * q11EdgeS003G005082F04LogY) = N3.frac (5070502652314264823025) (229008525042080754459889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082F04LogY ^ 2) = (q11EdgeS003G005082F04LogY * q11EdgeS003G005082F04LogY) := pow_two q11EdgeS003G005082F04LogY
  have hBridge10 : (q11EdgeS003G005082F04LogY ^ 2) = N3.frac (5070502652314264823025) (229008525042080754459889) := hBridge9.trans hBridge8
  have hInt11 : (229008525042080754459889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (229008525042080754459889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (52444904541949328021263493003363467964109892321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5070502652314264823025 : Int) * (5070502652314264823025 : Int) * (52444904541949328021263493003363467964109892321 : Int) = (25709997147125994341255908703590934570150625 : Int) * 229008525042080754459889 * 229008525042080754459889 := rfl
  have hBridge15 : (q11EdgeS003G005082F04LogP1 * (q11EdgeS003G005082F04LogY ^ 2)) = N3.frac (25709997147125994341255908703590934570150625) (52444904541949328021263493003363467964109892321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (52444904541949328021263493003363467964109892321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (52444904541949328021263493003363467964109892321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (25709997147125994341255908703590934570150625 : Int) * 52444904541949328021263493003363467964109892321 = (25709997147125994341255908703590934570150625 : Int) * 52444904541949328021263493003363467964109892321 := rfl
  have hBridge19 : (q11EdgeS003G005082F04LogP1 * (q11EdgeS003G005082F04LogY ^ 2)) = q11EdgeS003G005082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082F04LogY ^ 2) 1 q11EdgeS003G005082F04LogP1 q11EdgeS003G005082F04LogP2 q11EdgeS003G005082F04LogP1_exact hBridge19
theorem q11EdgeS003G005082F04LogP3_exact : (q11EdgeS003G005082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G005082F04LogP3 := by
  have hBridge1 : q11EdgeS003G005082F04LogP3 = N3.frac (130362608725494536188889883591259655266076786336640240613218140625) (12010330235124537385592808226868718169971665180149447651273024303612369) := rfl
  have hBridge2 : q11EdgeS003G005082F04LogP2 = N3.frac (25709997147125994341255908703590934570150625) (52444904541949328021263493003363467964109892321) := rfl
  have hBridge3 : q11EdgeS003G005082F04LogY = N3.frac (-71207462055) (478548351833) := rfl
  have hInt4 : (478548351833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (478548351833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (229008525042080754459889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-71207462055 : Int) * (-71207462055 : Int) * (229008525042080754459889 : Int) = (5070502652314264823025 : Int) * 478548351833 * 478548351833 := rfl
  have hBridge8 : (q11EdgeS003G005082F04LogY * q11EdgeS003G005082F04LogY) = N3.frac (5070502652314264823025) (229008525042080754459889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082F04LogY ^ 2) = (q11EdgeS003G005082F04LogY * q11EdgeS003G005082F04LogY) := pow_two q11EdgeS003G005082F04LogY
  have hBridge10 : (q11EdgeS003G005082F04LogY ^ 2) = N3.frac (5070502652314264823025) (229008525042080754459889) := hBridge9.trans hBridge8
  have hInt11 : (52444904541949328021263493003363467964109892321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (229008525042080754459889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12010330235124537385592808226868718169971665180149447651273024303612369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25709997147125994341255908703590934570150625 : Int) * (5070502652314264823025 : Int) * (12010330235124537385592808226868718169971665180149447651273024303612369 : Int) = (130362608725494536188889883591259655266076786336640240613218140625 : Int) * 52444904541949328021263493003363467964109892321 * 229008525042080754459889 := rfl
  have hBridge15 : (q11EdgeS003G005082F04LogP2 * (q11EdgeS003G005082F04LogY ^ 2)) = N3.frac (130362608725494536188889883591259655266076786336640240613218140625) (12010330235124537385592808226868718169971665180149447651273024303612369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12010330235124537385592808226868718169971665180149447651273024303612369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12010330235124537385592808226868718169971665180149447651273024303612369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (130362608725494536188889883591259655266076786336640240613218140625 : Int) * 12010330235124537385592808226868718169971665180149447651273024303612369 = (130362608725494536188889883591259655266076786336640240613218140625 : Int) * 12010330235124537385592808226868718169971665180149447651273024303612369 := rfl
  have hBridge19 : (q11EdgeS003G005082F04LogP2 * (q11EdgeS003G005082F04LogY ^ 2)) = q11EdgeS003G005082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082F04LogY ^ 2) 2 q11EdgeS003G005082F04LogP2 q11EdgeS003G005082F04LogP3 q11EdgeS003G005082F04LogP2_exact hBridge19
theorem q11EdgeS003G005082F04LogP4_exact : (q11EdgeS003G005082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G005082F04LogP4 := by
  have hBridge1 : q11EdgeS003G005082F04LogP4 = N3.frac (661003953305226767917470988906459303285268177754587835343385671582977853939235187890625) (2750468012414177255588421841231192997632840036952220046069083385942268049898358285210214767041) := rfl
  have hBridge2 : q11EdgeS003G005082F04LogP3 = N3.frac (130362608725494536188889883591259655266076786336640240613218140625) (12010330235124537385592808226868718169971665180149447651273024303612369) := rfl
  have hBridge3 : q11EdgeS003G005082F04LogY = N3.frac (-71207462055) (478548351833) := rfl
  have hInt4 : (478548351833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (478548351833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (229008525042080754459889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-71207462055 : Int) * (-71207462055 : Int) * (229008525042080754459889 : Int) = (5070502652314264823025 : Int) * 478548351833 * 478548351833 := rfl
  have hBridge8 : (q11EdgeS003G005082F04LogY * q11EdgeS003G005082F04LogY) = N3.frac (5070502652314264823025) (229008525042080754459889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082F04LogY ^ 2) = (q11EdgeS003G005082F04LogY * q11EdgeS003G005082F04LogY) := pow_two q11EdgeS003G005082F04LogY
  have hBridge10 : (q11EdgeS003G005082F04LogY ^ 2) = N3.frac (5070502652314264823025) (229008525042080754459889) := hBridge9.trans hBridge8
  have hInt11 : (12010330235124537385592808226868718169971665180149447651273024303612369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (229008525042080754459889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2750468012414177255588421841231192997632840036952220046069083385942268049898358285210214767041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (130362608725494536188889883591259655266076786336640240613218140625 : Int) * (5070502652314264823025 : Int) * (2750468012414177255588421841231192997632840036952220046069083385942268049898358285210214767041 : Int) = (661003953305226767917470988906459303285268177754587835343385671582977853939235187890625 : Int) * 12010330235124537385592808226868718169971665180149447651273024303612369 * 229008525042080754459889 := rfl
  have hBridge15 : (q11EdgeS003G005082F04LogP3 * (q11EdgeS003G005082F04LogY ^ 2)) = N3.frac (661003953305226767917470988906459303285268177754587835343385671582977853939235187890625) (2750468012414177255588421841231192997632840036952220046069083385942268049898358285210214767041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2750468012414177255588421841231192997632840036952220046069083385942268049898358285210214767041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2750468012414177255588421841231192997632840036952220046069083385942268049898358285210214767041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (661003953305226767917470988906459303285268177754587835343385671582977853939235187890625 : Int) * 2750468012414177255588421841231192997632840036952220046069083385942268049898358285210214767041 = (661003953305226767917470988906459303285268177754587835343385671582977853939235187890625 : Int) * 2750468012414177255588421841231192997632840036952220046069083385942268049898358285210214767041 := rfl
  have hBridge19 : (q11EdgeS003G005082F04LogP3 * (q11EdgeS003G005082F04LogY ^ 2)) = q11EdgeS003G005082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082F04LogY ^ 2) 3 q11EdgeS003G005082F04LogP3 q11EdgeS003G005082F04LogP4 q11EdgeS003G005082F04LogP3_exact hBridge19
theorem q11EdgeS003G005082F04LogP5_exact : (q11EdgeS003G005082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G005082F04LogP5 := by
  have hBridge1 : q11EdgeS003G005082F04LogP5 = N3.frac (3351622298424366782591217620410341245372284779062154629247286166376297184640505973921840393863799888681640625) (629880622698394191471032415904094761022605810225255648630419287583065830997837760104956849936777003851060087913718449) := rfl
  have hBridge2 : q11EdgeS003G005082F04LogP4 = N3.frac (661003953305226767917470988906459303285268177754587835343385671582977853939235187890625) (2750468012414177255588421841231192997632840036952220046069083385942268049898358285210214767041) := rfl
  have hBridge3 : q11EdgeS003G005082F04LogY = N3.frac (-71207462055) (478548351833) := rfl
  have hInt4 : (478548351833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (478548351833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (229008525042080754459889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-71207462055 : Int) * (-71207462055 : Int) * (229008525042080754459889 : Int) = (5070502652314264823025 : Int) * 478548351833 * 478548351833 := rfl
  have hBridge8 : (q11EdgeS003G005082F04LogY * q11EdgeS003G005082F04LogY) = N3.frac (5070502652314264823025) (229008525042080754459889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082F04LogY ^ 2) = (q11EdgeS003G005082F04LogY * q11EdgeS003G005082F04LogY) := pow_two q11EdgeS003G005082F04LogY
  have hBridge10 : (q11EdgeS003G005082F04LogY ^ 2) = N3.frac (5070502652314264823025) (229008525042080754459889) := hBridge9.trans hBridge8
  have hInt11 : (2750468012414177255588421841231192997632840036952220046069083385942268049898358285210214767041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (229008525042080754459889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (629880622698394191471032415904094761022605810225255648630419287583065830997837760104956849936777003851060087913718449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (661003953305226767917470988906459303285268177754587835343385671582977853939235187890625 : Int) * (5070502652314264823025 : Int) * (629880622698394191471032415904094761022605810225255648630419287583065830997837760104956849936777003851060087913718449 : Int) = (3351622298424366782591217620410341245372284779062154629247286166376297184640505973921840393863799888681640625 : Int) * 2750468012414177255588421841231192997632840036952220046069083385942268049898358285210214767041 * 229008525042080754459889 := rfl
  have hBridge15 : (q11EdgeS003G005082F04LogP4 * (q11EdgeS003G005082F04LogY ^ 2)) = N3.frac (3351622298424366782591217620410341245372284779062154629247286166376297184640505973921840393863799888681640625) (629880622698394191471032415904094761022605810225255648630419287583065830997837760104956849936777003851060087913718449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (629880622698394191471032415904094761022605810225255648630419287583065830997837760104956849936777003851060087913718449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (629880622698394191471032415904094761022605810225255648630419287583065830997837760104956849936777003851060087913718449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3351622298424366782591217620410341245372284779062154629247286166376297184640505973921840393863799888681640625 : Int) * 629880622698394191471032415904094761022605810225255648630419287583065830997837760104956849936777003851060087913718449 = (3351622298424366782591217620410341245372284779062154629247286166376297184640505973921840393863799888681640625 : Int) * 629880622698394191471032415904094761022605810225255648630419287583065830997837760104956849936777003851060087913718449 := rfl
  have hBridge19 : (q11EdgeS003G005082F04LogP4 * (q11EdgeS003G005082F04LogY ^ 2)) = q11EdgeS003G005082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082F04LogY ^ 2) 4 q11EdgeS003G005082F04LogP4 q11EdgeS003G005082F04LogP5 q11EdgeS003G005082F04LogP4_exact hBridge19
theorem q11EdgeS003G005082F04LogP6_exact : (q11EdgeS003G005082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G005082F04LogP6 := by
  have hBridge1 : q11EdgeS003G005082F04LogP6 = N3.frac (16994409753716384181010453739478482269282670218890668296764310520449510980697596947678388915948124298917466940743987991582275390625) (144248032356746625480161825651846502223121974205115012931755422176758426885347247178254160659319957945563519831978940993553457048182609792161) := rfl
  have hBridge2 : q11EdgeS003G005082F04LogP5 = N3.frac (3351622298424366782591217620410341245372284779062154629247286166376297184640505973921840393863799888681640625) (629880622698394191471032415904094761022605810225255648630419287583065830997837760104956849936777003851060087913718449) := rfl
  have hBridge3 : q11EdgeS003G005082F04LogY = N3.frac (-71207462055) (478548351833) := rfl
  have hInt4 : (478548351833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (478548351833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (229008525042080754459889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-71207462055 : Int) * (-71207462055 : Int) * (229008525042080754459889 : Int) = (5070502652314264823025 : Int) * 478548351833 * 478548351833 := rfl
  have hBridge8 : (q11EdgeS003G005082F04LogY * q11EdgeS003G005082F04LogY) = N3.frac (5070502652314264823025) (229008525042080754459889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082F04LogY ^ 2) = (q11EdgeS003G005082F04LogY * q11EdgeS003G005082F04LogY) := pow_two q11EdgeS003G005082F04LogY
  have hBridge10 : (q11EdgeS003G005082F04LogY ^ 2) = N3.frac (5070502652314264823025) (229008525042080754459889) := hBridge9.trans hBridge8
  have hInt11 : (629880622698394191471032415904094761022605810225255648630419287583065830997837760104956849936777003851060087913718449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (229008525042080754459889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (144248032356746625480161825651846502223121974205115012931755422176758426885347247178254160659319957945563519831978940993553457048182609792161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3351622298424366782591217620410341245372284779062154629247286166376297184640505973921840393863799888681640625 : Int) * (5070502652314264823025 : Int) * (144248032356746625480161825651846502223121974205115012931755422176758426885347247178254160659319957945563519831978940993553457048182609792161 : Int) = (16994409753716384181010453739478482269282670218890668296764310520449510980697596947678388915948124298917466940743987991582275390625 : Int) * 629880622698394191471032415904094761022605810225255648630419287583065830997837760104956849936777003851060087913718449 * 229008525042080754459889 := rfl
  have hBridge15 : (q11EdgeS003G005082F04LogP5 * (q11EdgeS003G005082F04LogY ^ 2)) = N3.frac (16994409753716384181010453739478482269282670218890668296764310520449510980697596947678388915948124298917466940743987991582275390625) (144248032356746625480161825651846502223121974205115012931755422176758426885347247178254160659319957945563519831978940993553457048182609792161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (144248032356746625480161825651846502223121974205115012931755422176758426885347247178254160659319957945563519831978940993553457048182609792161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (144248032356746625480161825651846502223121974205115012931755422176758426885347247178254160659319957945563519831978940993553457048182609792161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16994409753716384181010453739478482269282670218890668296764310520449510980697596947678388915948124298917466940743987991582275390625 : Int) * 144248032356746625480161825651846502223121974205115012931755422176758426885347247178254160659319957945563519831978940993553457048182609792161 = (16994409753716384181010453739478482269282670218890668296764310520449510980697596947678388915948124298917466940743987991582275390625 : Int) * 144248032356746625480161825651846502223121974205115012931755422176758426885347247178254160659319957945563519831978940993553457048182609792161 := rfl
  have hBridge19 : (q11EdgeS003G005082F04LogP5 * (q11EdgeS003G005082F04LogY ^ 2)) = q11EdgeS003G005082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082F04LogY ^ 2) 5 q11EdgeS003G005082F04LogP5 q11EdgeS003G005082F04LogP6 q11EdgeS003G005082F04LogP5_exact hBridge19
def q11EdgeS003G005082F04LogPositive : QI := ⟨((2121540275503 : Rat) / 549755813888), ((4243080551087 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G005082F04LogPositive_exact : logPos q11EdgeS003G005082F04LogArgument q11EdgeS003G005082F04LogK = q11EdgeS003G005082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G005082F04LogArgument q11EdgeS003G005082F04LogK q11EdgeS003G005082F04LogDown q11EdgeS003G005082F04LogUp q11EdgeS003G005082F04LogY q11EdgeS003G005082F04LogH0 q11EdgeS003G005082F04LogP6 q11EdgeS003G005082F04LogPositive
    q11EdgeS003G005082F04LogDown_exact q11EdgeS003G005082F04LogUp_exact q11EdgeS003G005082F04LogY_exact q11EdgeS003G005082F04LogH0_exact q11EdgeS003G005082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G005082F04LogDown = N3.frac (203670444889) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G005082F04LogUp = N3.frac (814681779557) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G005082F04LogY = N3.frac (-71207462055) (478548351833) := rfl
  have hBridge7 : q11EdgeS003G005082F04LogH0 = N3.frac (48863593656672803351041556583823439248076977281995940133695708233425177698416059562701843597464858186818539821157251548) (48500807947776352743269496024615296598740647387344684944542285143896068986833507528081677445131829296531626769356320573) := rfl
  have hBridge8 : q11EdgeS003G005082F04LogP6 = N3.frac (16994409753716384181010453739478482269282670218890668296764310520449510980697596947678388915948124298917466940743987991582275390625) (144248032356746625480161825651846502223121974205115012931755422176758426885347247178254160659319957945563519831978940993553457048182609792161) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (203670444889 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 203670444888 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G005082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (478548351833 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 478548351832 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-71207462055 : Int) * 1 < (0 : Int) * 478548351833 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 71207462054 rfl
  have hBridge16 : q11EdgeS003G005082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G005082F04LogY) = N3.frac (71207462055) (478548351833) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-71207462055) (478548351833))
  have hInt18 : (478548351833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (48500807947776352743269496024615296598740647387344684944542285143896068986833507528081677445131829296531626769356320573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (23209981705977240742583645506324195785207787550637216522483359564186985053896841205141884705573767199263513813833769640510340160309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-71207462055 : Int) * (48863593656672803351041556583823439248076977281995940133695708233425177698416059562701843597464858186818539821157251548 : Int) * (23209981705977240742583645506324195785207787550637216522483359564186985053896841205141884705573767199263513813833769640510340160309 : Int) = (-3479452491178467342169768485170742977077039091526822941734188770947974423641593794913711421245023583533837275485561475792300011140 : Int) * 478548351833 * 48500807947776352743269496024615296598740647387344684944542285143896068986833507528081677445131829296531626769356320573 := rfl
  have hBridge22 : (q11EdgeS003G005082F04LogY * q11EdgeS003G005082F04LogH0) = N3.frac (-3479452491178467342169768485170742977077039091526822941734188770947974423641593794913711421245023583533837275485561475792300011140) (23209981705977240742583645506324195785207787550637216522483359564186985053896841205141884705573767199263513813833769640510340160309) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (23209981705977240742583645506324195785207787550637216522483359564186985053896841205141884705573767199263513813833769640510340160309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23209981705977240742583645506324195785207787550637216522483359564186985053896841205141884705573767199263513813833769640510340160309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-3479452491178467342169768485170742977077039091526822941734188770947974423641593794913711421245023583533837275485561475792300011140 : Int) * (23209981705977240742583645506324195785207787550637216522483359564186985053896841205141884705573767199263513813833769640510340160309 : Int) = (-6958904982356934684339536970341485954154078183053645883468377541895948847283187589827422842490047167067674550971122951584600022280 : Int) * 1 * 23209981705977240742583645506324195785207787550637216522483359564186985053896841205141884705573767199263513813833769640510340160309 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G005082F04LogY * q11EdgeS003G005082F04LogH0)) = N3.frac (-6958904982356934684339536970341485954154078183053645883468377541895948847283187589827422842490047167067674550971122951584600022280) (23209981705977240742583645506324195785207787550637216522483359564186985053896841205141884705573767199263513813833769640510340160309) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (478548351833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (144248032356746625480161825651846502223121974205115012931755422176758426885347247178254160659319957945563519831978940993553457048182609792161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (69029658139474352301515963903815444511980991179582929716696038590148842384576760795037188541892354485452295150003731299229766348387145184051213233381113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (71207462055 : Int) * (16994409753716384181010453739478482269282670218890668296764310520449510980697596947678388915948124298917466940743987991582275390625 : Int) * (69029658139474352301515963903815444511980991179582929716696038590148842384576760795037188541892354485452295150003731299229766348387145184051213233381113 : Int) = (1210128787684881321801104136212246881678936031680735806935436120663145854701329972081492699075908645363589004759744458379970534288489990234375 : Int) * 478548351833 * 144248032356746625480161825651846502223121974205115012931755422176758426885347247178254160659319957945563519831978940993553457048182609792161 := rfl
  have hBridge32 : ((-q11EdgeS003G005082F04LogY) * q11EdgeS003G005082F04LogP6) = N3.frac (1210128787684881321801104136212246881678936031680735806935436120663145854701329972081492699075908645363589004759744458379970534288489990234375) (69029658139474352301515963903815444511980991179582929716696038590148842384576760795037188541892354485452295150003731299229766348387145184051213233381113) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (478548351833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (478548351833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (229008525042080754459889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-71207462055 : Int) * (-71207462055 : Int) * (229008525042080754459889 : Int) = (5070502652314264823025 : Int) * 478548351833 * 478548351833 := rfl
  have hBridge37 : (q11EdgeS003G005082F04LogY * q11EdgeS003G005082F04LogY) = N3.frac (5070502652314264823025) (229008525042080754459889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G005082F04LogY ^ 2) = (q11EdgeS003G005082F04LogY * q11EdgeS003G005082F04LogY) := pow_two q11EdgeS003G005082F04LogY
  have hBridge39 : (q11EdgeS003G005082F04LogY ^ 2) = N3.frac (5070502652314264823025) (229008525042080754459889) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (229008525042080754459889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (229008525042080754459889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 229008525042080754459889 - (5070502652314264823025 : Int) * 1) * (229008525042080754459889 : Int) = (223938022389766489636864 : Int) * 1 * 229008525042080754459889 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G005082F04LogY ^ 2)) = N3.frac (223938022389766489636864) (229008525042080754459889) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (69029658139474352301515963903815444511980991179582929716696038590148842384576760795037188541892354485452295150003731299229766348387145184051213233381113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (229008525042080754459889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (67501264973236389129695765864616865467345048074994976899363533455441095490205137934633733823401049707757381469226564268990689999957112852094978713714688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (223938022389766489636864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1210128787684881321801104136212246881678936031680735806935436120663145854701329972081492699075908645363589004759744458379970534288489990234375 : Int) * 229008525042080754459889 * (67501264973236389129695765864616865467345048074994976899363533455441095490205137934633733823401049707757381469226564268990689999957112852094978713714688 : Int) = (1210128787684881321801104136212246881678936031680735806935436120663145854701329972081492699075908645363589004759744458379970534288489990234375 : Int) * 69029658139474352301515963903815444511980991179582929716696038590148842384576760795037188541892354485452295150003731299229766348387145184051213233381113 * (223938022389766489636864 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G005082F04LogY) * q11EdgeS003G005082F04LogP6) / ((1 : Rat) - (q11EdgeS003G005082F04LogY ^ 2))) = N3.frac (1210128787684881321801104136212246881678936031680735806935436120663145854701329972081492699075908645363589004759744458379970534288489990234375) (67501264973236389129695765864616865467345048074994976899363533455441095490205137934633733823401049707757381469226564268990689999957112852094978713714688) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (67501264973236389129695765864616865467345048074994976899363533455441095490205137934633733823401049707757381469226564268990689999957112852094978713714688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (33750632486618194564847882932308432733672524037497488449681766727720547745102568967316866911700524853878690734613282134495344999978556426047489356857344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1210128787684881321801104136212246881678936031680735806935436120663145854701329972081492699075908645363589004759744458379970534288489990234375 : Int) * (33750632486618194564847882932308432733672524037497488449681766727720547745102568967316866911700524853878690734613282134495344999978556426047489356857344 : Int) = (1210128787684881321801104136212246881678936031680735806935436120663145854701329972081492699075908645363589004759744458379970534288489990234375 : Int) * 1 * 67501264973236389129695765864616865467345048074994976899363533455441095490205137934633733823401049707757381469226564268990689999957112852094978713714688 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G005082F04LogY) * q11EdgeS003G005082F04LogP6) / ((1 : Rat) - (q11EdgeS003G005082F04LogY ^ 2)))) = N3.frac (1210128787684881321801104136212246881678936031680735806935436120663145854701329972081492699075908645363589004759744458379970534288489990234375) (33750632486618194564847882932308432733672524037497488449681766727720547745102568967316866911700524853878690734613282134495344999978556426047489356857344) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS003G005082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS003G005082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G005082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G005082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((814681779557 : Int) * 274877906944 - (203670444889 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS003G005082F04LogUp - q11EdgeS003G005082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (814681779556 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (203670444889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (814681779556 : Int) = (1 : Int) * 1099511627776 * (203670444889 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G005082F04LogUp - q11EdgeS003G005082F04LogDown) / q11EdgeS003G005082F04LogDown) = N3.frac (1) (814681779556) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (23209981705977240742583645506324195785207787550637216522483359564186985053896841205141884705573767199263513813833769640510340160309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (33750632486618194564847882932308432733672524037497488449681766727720547745102568967316866911700524853878690734613282134495344999978556426047489356857344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (2598798701469600981493286985787749320492784350887306610625496038034482176372897810483398752200940413748659186565222724356141564998348844805656680478015488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-6958904982356934684339536970341485954154078183053645883468377541895948847283187589827422842490047167067674550971122951584600022280 : Int) * 33750632486618194564847882932308432733672524037497488449681766727720547745102568967316866911700524853878690734613282134495344999978556426047489356857344 - (1210128787684881321801104136212246881678936031680735806935436120663145854701329972081492699075908645363589004759744458379970534288489990234375 : Int) * 23209981705977240742583645506324195785207787550637216522483359564186985053896841205141884705573767199263513813833769640510340160309) * (2598798701469600981493286985787749320492784350887306610625496038034482176372897810483398752200940413748659186565222724356141564998348844805656680478015488 : Int) = (-779181709966832325593703724246313262856822977898976828528942991585253933108170372358045995348477645690563016691074746881855679848587188515899771002711835 : Int) * 23209981705977240742583645506324195785207787550637216522483359564186985053896841205141884705573767199263513813833769640510340160309 * 33750632486618194564847882932308432733672524037497488449681766727720547745102568967316866911700524853878690734613282134495344999978556426047489356857344 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G005082F04LogY * q11EdgeS003G005082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G005082F04LogY) * q11EdgeS003G005082F04LogP6) / ((1 : Rat) - (q11EdgeS003G005082F04LogY ^ 2))))) = N3.frac (-779181709966832325593703724246313262856822977898976828528942991585253933108170372358045995348477645690563016691074746881855679848587188515899771002711835) (2598798701469600981493286985787749320492784350887306610625496038034482176372897810483398752200940413748659186565222724356141564998348844805656680478015488) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G005082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2598798701469600981493286985787749320492784350887306610625496038034482176372897810483398752200940413748659186565222724356141564998348844805656680478015488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1239203787550735941645282261747240696188347030109074883759258288399926269709061532251071334934683043360070794375048982790060789584326193240002002944000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-779181709966832325593703724246313262856822977898976828528942991585253933108170372358045995348477645690563016691074746881855679848587188515899771002711835 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 2598798701469600981493286985787749320492784350887306610625496038034482176372897810483398752200940413748659186565222724356141564998348844805656680478015488) * (1239203787550735941645282261747240696188347030109074883759258288399926269709061532251071334934683043360070794375048982790060789584326193240002002944000000000000000000000 : Int) = (4782160876575552553525677614088664383513411793519595820815215630106948833622266978653607694462498400208768265443244539458877742745629498666487718448219656521776178057513 : Int) * 2598798701469600981493286985787749320492784350887306610625496038034482176372897810483398752200940413748659186565222724356141564998348844805656680478015488 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G005082F04LogY * q11EdgeS003G005082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G005082F04LogY) * q11EdgeS003G005082F04LogP6) / ((1 : Rat) - (q11EdgeS003G005082F04LogY ^ 2))))) + ((q11EdgeS003G005082F04LogK : Rat) * L2.lo)) = N3.frac (4782160876575552553525677614088664383513411793519595820815215630106948833622266978653607694462498400208768265443244539458877742745629498666487718448219656521776178057513) (1239203787550735941645282261747240696188347030109074883759258288399926269709061532251071334934683043360070794375048982790060789584326193240002002944000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (23209981705977240742583645506324195785207787550637216522483359564186985053896841205141884705573767199263513813833769640510340160309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (33750632486618194564847882932308432733672524037497488449681766727720547745102568967316866911700524853878690734613282134495344999978556426047489356857344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (2598798701469600981493286985787749320492784350887306610625496038034482176372897810483398752200940413748659186565222724356141564998348844805656680478015488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-6958904982356934684339536970341485954154078183053645883468377541895948847283187589827422842490047167067674550971122951584600022280 : Int) * 33750632486618194564847882932308432733672524037497488449681766727720547745102568967316866911700524853878690734613282134495344999978556426047489356857344 + (1210128787684881321801104136212246881678936031680735806935436120663145854701329972081492699075908645363589004759744458379970534288489990234375 : Int) * 23209981705977240742583645506324195785207787550637216522483359564186985053896841205141884705573767199263513813833769640510340160309) * (2598798701469600981493286985787749320492784350887306610625496038034482176372897810483398752200940413748659186565222724356141564998348844805656680478015488 : Int) = (-779181709780472492290232000688943225880136958120420679650109677317196770526045910734041179647927770032873085305082040148855033258071726235472312506618085 : Int) * 23209981705977240742583645506324195785207787550637216522483359564186985053896841205141884705573767199263513813833769640510340160309 * 33750632486618194564847882932308432733672524037497488449681766727720547745102568967316866911700524853878690734613282134495344999978556426047489356857344 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G005082F04LogY * q11EdgeS003G005082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G005082F04LogY) * q11EdgeS003G005082F04LogP6) / ((1 : Rat) - (q11EdgeS003G005082F04LogY ^ 2))))) = N3.frac (-779181709780472492290232000688943225880136958120420679650109677317196770526045910734041179647927770032873085305082040148855033258071726235472312506618085) (2598798701469600981493286985787749320492784350887306610625496038034482176372897810483398752200940413748659186565222724356141564998348844805656680478015488) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2598798701469600981493286985787749320492784350887306610625496038034482176372897810483398752200940413748659186565222724356141564998348844805656680478015488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (814681779556 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (2598798701469600981493286985787749320492784350887306610625496038034482176372897810483398752200940413748659186565222724356141564998348844805656680478015488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-779181709780472492290232000688943225880136958120420679650109677317196770526045910734041179647927770032873085305082040148855033258071726235472312506618085 : Int) * 814681779556 + (1 : Int) * 2598798701469600981493286985787749320492784350887306610625496038034482176372897810483398752200940413748659186565222724356141564998348844805656680478015488) * (2598798701469600981493286985787749320492784350887306610625496038034482176372897810483398752200940413748659186565222724356141564998348844805656680478015488 : Int) = (-779181709777282536694458223514232329496325125094149688031085588071611590429009369497710692277246502133665343895918702321128304522507259427844710834475237 : Int) * 2598798701469600981493286985787749320492784350887306610625496038034482176372897810483398752200940413748659186565222724356141564998348844805656680478015488 * 814681779556 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G005082F04LogY * q11EdgeS003G005082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G005082F04LogY) * q11EdgeS003G005082F04LogP6) / ((1 : Rat) - (q11EdgeS003G005082F04LogY ^ 2))))) + ((q11EdgeS003G005082F04LogUp - q11EdgeS003G005082F04LogDown) / q11EdgeS003G005082F04LogDown)) = N3.frac (-779181709777282536694458223514232329496325125094149688031085588071611590429009369497710692277246502133665343895918702321128304522507259427844710834475237) (2598798701469600981493286985787749320492784350887306610625496038034482176372897810483398752200940413748659186565222724356141564998348844805656680478015488) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G005082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2598798701469600981493286985787749320492784350887306610625496038034482176372897810483398752200940413748659186565222724356141564998348844805656680478015488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1239203787550735941645282261747240696188347030109074883759258288399926269709061532251071334934683043360070794375048982790060789584326193240002002944000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-779181709777282536694458223514232329496325125094149688031085588071611590429009369497710692277246502133665343895918702321128304522507259427844710834475237 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 2598798701469600981493286985787749320492784350887306610625496038034482176372897810483398752200940413748659186565222724356141564998348844805656680478015488) * (1239203787550735941645282261747240696188347030109074883759258288399926269709061532251071334934683043360070794375048982790060789584326193240002002944000000000000000000000 : Int) = (4782160876665936936209831310597500433189094612275486493699591254581934996925124367669063987630312907893379617080303601960412839126564817343527775419877739039797733043927 : Int) * 2598798701469600981493286985787749320492784350887306610625496038034482176372897810483398752200940413748659186565222724356141564998348844805656680478015488 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G005082F04LogY * q11EdgeS003G005082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G005082F04LogY) * q11EdgeS003G005082F04LogP6) / ((1 : Rat) - (q11EdgeS003G005082F04LogY ^ 2))))) + ((q11EdgeS003G005082F04LogUp - q11EdgeS003G005082F04LogDown) / q11EdgeS003G005082F04LogDown)) + ((q11EdgeS003G005082F04LogK : Rat) * L2.hi)) = N3.frac (4782160876665936936209831310597500433189094612275486493699591254581934996925124367669063987630312907893379617080303601960412839126564817343527775419877739039797733043927) (1239203787550735941645282261747240696188347030109074883759258288399926269709061532251071334934683043360070794375048982790060789584326193240002002944000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1239203787550735941645282261747240696188347030109074883759258288399926269709061532251071334934683043360070794375048982790060789584326193240002002944000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4243080551006 : Int) * 1239203787550735941645282261747240696188347030109074883759258288399926269709061532251071334934683043360070794375048982790060789584326193240002002944000000000000000000000 ≤ (4782160876575552553525677614088664383513411793519595820815215630106948833622266978653607694462498400208768265443244539458877742745629498666487718448219656521776178057513 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 789994316578639905151357623628378548569279035995501769497210457864390443647241624913172761124517909422890408163182850725455874566601599543225149793739926756132376281088 rfl
  have hInt115 : (4782160876575552553525677614088664383513411793519595820815215630106948833622266978653607694462498400208768265443244539458877742745629498666487718448219656521776178057513 : Int) * 1099511627776 < ((4243080551006 : Int)+1) * 1239203787550735941645282261747240696188347030109074883759258288399926269709061532251071334934683043360070794375048982790060789584326193240002002944000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 449209470972096036493924638118862147619067994113573114262047830535535826061819907337898573810165133937180386211866132064604915017724593696776853150260073243867623718911 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G005082F04LogY * q11EdgeS003G005082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G005082F04LogY) * q11EdgeS003G005082F04LogP6) / ((1 : Rat) - (q11EdgeS003G005082F04LogY ^ 2))))) + ((q11EdgeS003G005082F04LogK : Rat) * L2.lo))) = N3.frac (4243080551006) 1099511627776 := root129_rdn_cert (4243080551006 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1239203787550735941645282261747240696188347030109074883759258288399926269709061532251071334934683043360070794375048982790060789584326193240002002944000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4243080551087 : Int)-1) * 1239203787550735941645282261747240696188347030109074883759258288399926269709061532251071334934683043360070794375048982790060789584326193240002002944000000000000000000000 < (4782160876665936936209831310597500433189094612275486493699591254581934996925124367669063987630312907893379617080303601960412839126564817343527775419877739039797733043927 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1032371043102503502926590029868735788066853559065298972665089194071973135295929969154262843084962505007559034674640548115831519782114018806620321370548704922879081316351 rfl
  have hInt119 : (4782160876665936936209831310597500433189094612275486493699591254581934996925124367669063987630312907893379617080303601960412839126564817343527775419877739039797733043927 : Int) * 1099511627776 ≤ (4243080551087 : Int) * 1239203787550735941645282261747240696188347030109074883759258288399926269709061532251071334934683043360070794375048982790060789584326193240002002944000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 206832744448232438718692231878504908121493471043775911094169094327953134413131563096808491849720538352511759700408434674229269802212174433381681573451295077120918683648 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G005082F04LogY * q11EdgeS003G005082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G005082F04LogY) * q11EdgeS003G005082F04LogP6) / ((1 : Rat) - (q11EdgeS003G005082F04LogY ^ 2))))) + ((q11EdgeS003G005082F04LogUp - q11EdgeS003G005082F04LogDown) / q11EdgeS003G005082F04LogDown)) + ((q11EdgeS003G005082F04LogK : Rat) * L2.hi))) = N3.frac (4243080551087) 1099511627776 := root129_rup_cert (4243080551087 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G005082F04LogPositive.lo = N3.frac (2121540275503) (549755813888) := rfl
  have hBridge122 : q11EdgeS003G005082F04LogPositive.hi = N3.frac (4243080551087) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4243080551006 : Int) * 549755813888 = (2121540275503 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G005082F04LogY * q11EdgeS003G005082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G005082F04LogY) * q11EdgeS003G005082F04LogP6) / ((1 : Rat) - (q11EdgeS003G005082F04LogY ^ 2))))) + ((q11EdgeS003G005082F04LogK : Rat) * L2.lo))) = q11EdgeS003G005082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4243080551087 : Int) * 1099511627776 = (4243080551087 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G005082F04LogY * q11EdgeS003G005082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G005082F04LogY) * q11EdgeS003G005082F04LogP6) / ((1 : Rat) - (q11EdgeS003G005082F04LogY ^ 2))))) + ((q11EdgeS003G005082F04LogUp - q11EdgeS003G005082F04LogDown) / q11EdgeS003G005082F04LogDown)) + ((q11EdgeS003G005082F04LogK : Rat) * L2.hi))) = q11EdgeS003G005082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G005082F04LogValue : QI := ⟨((2121540275503 : Rat) / 549755813888), ((4243080551087 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G005082F04LogValue_exact : logI q11EdgeS003G005082F04LogArgument = q11EdgeS003G005082F04LogValue := by
  refine q11LogI082_exact q11EdgeS003G005082F04LogArgument q11EdgeS003G005082F04LogK q11EdgeS003G005082F04LogPositive q11EdgeS003G005082F04LogValue q11EdgeS003G005082F04LogK_exact q11EdgeS003G005082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G005082F04LogArgument = N3.frac (120772623469857381222403251308258489064121) (2546832302238645700942492969128025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2546832302238645700942492969128025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2546832302238645700942492969128024999999 rfl
  have hInt7 : (0 : Int) * 2546832302238645700942492969128025000000 < (120772623469857381222403251308258489064121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 120772623469857381222403251308258489064120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G005082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G005082F04LogPositive.lo = N3.frac (2121540275503) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G005082F04LogPositive.hi = N3.frac (4243080551087) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G005082F04LogValue.lo = N3.frac (2121540275503) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G005082F04LogValue.hi = N3.frac (4243080551087) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2121540275503 : Int) * 549755813888 = (2121540275503 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G005082F04LogPositive.lo = q11EdgeS003G005082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4243080551087 : Int) * 1099511627776 = (4243080551087 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G005082F04LogPositive.hi = q11EdgeS003G005082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G005082F04AtanMagnitude : Rat := ((347347659546511587989 : Rat) / 11055626505000000000)
def q11EdgeS003G005082F04AtanReduced : Rat := ((11055626505000000000 : Rat) / 347347659546511587989)
def q11EdgeS003G005082F04AtanRatio : Rat := ((11055626505000000000 : Rat) / 347347659546511587989)
def q11EdgeS003G005082F04AtanDown : Rat := ((34996032247 : Rat) / 1099511627776)
def q11EdgeS003G005082F04AtanUp : Rat := ((4374504031 : Rat) / 137438953472)
def q11EdgeS003G005082F04AtanIndex : Nat := 0
theorem q11EdgeS003G005082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G005082F04AtanArgument = q11EdgeS003G005082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS003G005082F04AtanArgument = N3.frac (347347659546511587989) (11055626505000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (11055626505000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11055626504999999999 rfl
  have hInt5 : (0 : Int) * 11055626505000000000 ≤ (347347659546511587989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 347347659546511587989 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G005082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G005082F04AtanMagnitude = N3.frac (347347659546511587989) (11055626505000000000) := rfl
  have hInt8 : (11055626505000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11055626505000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (347347659546511587989 : Int) * 11055626505000000000 = (347347659546511587989 : Int) * 11055626505000000000 := rfl
  have hBridge11 : q11EdgeS003G005082F04AtanArgument = q11EdgeS003G005082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G005082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS003G005082F04AtanMagnitude = q11EdgeS003G005082F04AtanReduced := by
  have hBridge1 : q11EdgeS003G005082F04AtanMagnitude = N3.frac (347347659546511587989) (11055626505000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (11055626505000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11055626504999999999 rfl
  have hInt5 : (1 : Int) * 11055626505000000000 < (347347659546511587989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 336292033041511587988 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G005082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (11055626505000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (347347659546511587989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (347347659546511587989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 11055626505000000000 * (347347659546511587989 : Int) = (11055626505000000000 : Int) * 1 * (347347659546511587989 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G005082F04AtanMagnitude) = N3.frac (11055626505000000000) (347347659546511587989) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G005082F04AtanReduced = N3.frac (11055626505000000000) (347347659546511587989) := rfl
  have hInt14 : (347347659546511587989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (347347659546511587989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11055626505000000000 : Int) * 347347659546511587989 = (11055626505000000000 : Int) * 347347659546511587989 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G005082F04AtanMagnitude) = q11EdgeS003G005082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G005082F04AtanIndex_exact : atIdx q11EdgeS003G005082F04AtanReduced = q11EdgeS003G005082F04AtanIndex := by
  have hBridge1 : q11EdgeS003G005082F04AtanReduced = N3.frac (11055626505000000000) (347347659546511587989) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (347347659546511587989 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 347347659546511587988 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (11055626505000000000 : Int) * 8 < (1 : Int) * 347347659546511587989 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 258902647506511587988 rfl
  have hBridge13 : q11EdgeS003G005082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G005082F04AtanIndex]
theorem q11EdgeS003G005082F04AtanRatio_exact : (q11EdgeS003G005082F04AtanReduced - (q11EdgeS003G005082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS003G005082F04AtanReduced * ((q11EdgeS003G005082F04AtanIndex : Rat) / 4)) = q11EdgeS003G005082F04AtanRatio := by
  have hBridge1 : q11EdgeS003G005082F04AtanReduced = N3.frac (11055626505000000000) (347347659546511587989) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G005082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G005082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G005082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G005082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (347347659546511587989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (347347659546511587989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((11055626505000000000 : Int) * 1 - (0 : Int) * 347347659546511587989) * (347347659546511587989 : Int) = (11055626505000000000 : Int) * 347347659546511587989 * 1 := rfl
  have hBridge16 : (q11EdgeS003G005082F04AtanReduced - ((q11EdgeS003G005082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (11055626505000000000) (347347659546511587989) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (347347659546511587989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11055626505000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 347347659546511587989 * 1 := rfl
  have hBridge22 : (q11EdgeS003G005082F04AtanReduced * ((q11EdgeS003G005082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G005082F04AtanReduced * ((q11EdgeS003G005082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (347347659546511587989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (347347659546511587989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (11055626505000000000 : Int) * 1 * (347347659546511587989 : Int) = (11055626505000000000 : Int) * 347347659546511587989 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G005082F04AtanReduced - ((q11EdgeS003G005082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G005082F04AtanReduced * ((q11EdgeS003G005082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (11055626505000000000) (347347659546511587989) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G005082F04AtanRatio = N3.frac (11055626505000000000) (347347659546511587989) := rfl
  have hInt35 : (347347659546511587989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (347347659546511587989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (11055626505000000000 : Int) * 347347659546511587989 = (11055626505000000000 : Int) * 347347659546511587989 := rfl
  have hBridge38 : ((q11EdgeS003G005082F04AtanReduced - ((q11EdgeS003G005082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G005082F04AtanReduced * ((q11EdgeS003G005082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G005082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G005082F04AtanDown_exact : rdn q11EdgeS003G005082F04AtanRatio = q11EdgeS003G005082F04AtanDown := by
  have hBridge1 : q11EdgeS003G005082F04AtanRatio = N3.frac (11055626505000000000) (347347659546511587989) := rfl
  have hInt2 : 0 < (347347659546511587989 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (34996032247 : Int) * 347347659546511587989 ≤ (11055626505000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 186342873257778118717 rfl
  have hInt4 : (11055626505000000000 : Int) * 1099511627776 < ((34996032247 : Int)+1) * 347347659546511587989 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 161004786288733469271 rfl
  have hBridge5 : (rdn q11EdgeS003G005082F04AtanRatio) = N3.frac (34996032247) 1099511627776 := root129_rdn_cert (34996032247 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G005082F04AtanDown = N3.frac (34996032247) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34996032247 : Int) * 1099511627776 = (34996032247 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G005082F04AtanRatio) = q11EdgeS003G005082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G005082F04AtanUp_exact : rup q11EdgeS003G005082F04AtanRatio = q11EdgeS003G005082F04AtanUp := by
  have hBridge1 : q11EdgeS003G005082F04AtanRatio = N3.frac (11055626505000000000) (347347659546511587989) := rfl
  have hInt2 : 0 < (347347659546511587989 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((34996032248 : Int)-1) * 347347659546511587989 < (11055626505000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 186342873257778118716 rfl
  have hInt4 : (11055626505000000000 : Int) * 1099511627776 ≤ (34996032248 : Int) * 347347659546511587989 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 161004786288733469272 rfl
  have hBridge5 : (rup q11EdgeS003G005082F04AtanRatio) = N3.frac (34996032248) 1099511627776 := root129_rup_cert (34996032248 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G005082F04AtanUp = N3.frac (4374504031) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34996032248 : Int) * 137438953472 = (4374504031 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G005082F04AtanRatio) = q11EdgeS003G005082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G005082F04AtanH0 : Rat := ((813134199393272129684492453443029880550530863494909931076694659558857401022502114201684637090641771284417128564071271960543 : Rat) / (315 * 2 ^ 400))
def q11EdgeS003G005082F04AtanH1 : Rat := ((224142411833695002767256046183545987410229149475602037342961725202884997187156784204055793497908433 : Rat) / (315 * 2 ^ 320))
def q11EdgeS003G005082F04AtanH2 : Rat := ((111230881482367032061108255002443346948141945033497889436291460435189222783 : Rat) / (315 * 2 ^ 240))
def q11EdgeS003G005082F04AtanH3 : Rat := ((13143159137926102562026875829562996669647335467069 : Rat) / (63 * 2 ^ 160))
def q11EdgeS003G005082F04AtanH4 : Rat := ((1207923774118511213358805 : Rat) / (9 * 2 ^ 80))
def q11EdgeS003G005082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G005082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G005082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G005082F04AtanP1 : Rat := ((1224722273033063869009 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G005082F04AtanP2 : Rat := ((1499944646063274642614846694347844310642081 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G005082F04AtanP3 : Rat := ((1837015616350388195424704687357236717120221316738708670867167729 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G005082F04AtanP4 : Rat := ((2249833941253882238839409158993731644095823438502352415790984704706492545230488010561 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G005082F04AtanP5 : Rat := ((2755421738479391340351350630737519288528987508741759280929209627870437169251776600500851788447333912604049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G005082F04AtanP6 : Rat := ((3374626374715196629437256413220264282719499274912348115846901938811819378367531317641321644842825417560560268265000730219017441 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G005082F04AtanH6_exact : hsum (-q11EdgeS003G005082F04AtanDown ^ 2) 6 0 = q11EdgeS003G005082F04AtanH6 := by
  have hBridge1 : q11EdgeS003G005082F04AtanDown = N3.frac (34996032247) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34996032247 : Int) * (34996032247 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1224722273033063869009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G005082F04AtanDown * q11EdgeS003G005082F04AtanDown) = N3.frac (1224722273033063869009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082F04AtanDown ^ 2) = (q11EdgeS003G005082F04AtanDown * q11EdgeS003G005082F04AtanDown) := pow_two q11EdgeS003G005082F04AtanDown
  have hBridge8 : (q11EdgeS003G005082F04AtanDown ^ 2) = N3.frac (1224722273033063869009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G005082F04AtanDown ^ 2)) = N3.frac (-1224722273033063869009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1224722273033063869009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G005082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G005082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G005082F04AtanH5_exact : hsum (-q11EdgeS003G005082F04AtanDown ^ 2) 5 1 = q11EdgeS003G005082F04AtanH5 := by
  have hBridge1 : q11EdgeS003G005082F04AtanDown = N3.frac (34996032247) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34996032247 : Int) * (34996032247 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1224722273033063869009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G005082F04AtanDown * q11EdgeS003G005082F04AtanDown) = N3.frac (1224722273033063869009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082F04AtanDown ^ 2) = (q11EdgeS003G005082F04AtanDown * q11EdgeS003G005082F04AtanDown) := pow_two q11EdgeS003G005082F04AtanDown
  have hBridge8 : (q11EdgeS003G005082F04AtanDown ^ 2) = N3.frac (1224722273033063869009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G005082F04AtanDown ^ 2)) = N3.frac (-1224722273033063869009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1224722273033063869009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G005082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G005082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1224722273033063869009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G005082F04AtanDown ^ 2)) * q11EdgeS003G005082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G005082F04AtanDown ^ 2)) * q11EdgeS003G005082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G005082F04AtanDown ^ 2)) * q11EdgeS003G005082F04AtanH6)) = q11EdgeS003G005082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G005082F04AtanDown ^ 2) 5 0 q11EdgeS003G005082F04AtanH6 q11EdgeS003G005082F04AtanH5 q11EdgeS003G005082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_5ccf70c968601a9f : q11EdgeS003G005082F04AtanH4 = N3.frac (1207923774118511213358805) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G005082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082F04AtanH4_exact : hsum (-q11EdgeS003G005082F04AtanDown ^ 2) 4 2 = q11EdgeS003G005082F04AtanH4 := by
  have hBridge1 : q11EdgeS003G005082F04AtanDown = N3.frac (34996032247) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34996032247 : Int) * (34996032247 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1224722273033063869009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G005082F04AtanDown * q11EdgeS003G005082F04AtanDown) = N3.frac (1224722273033063869009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082F04AtanDown ^ 2) = (q11EdgeS003G005082F04AtanDown * q11EdgeS003G005082F04AtanDown) := pow_two q11EdgeS003G005082F04AtanDown
  have hBridge8 : (q11EdgeS003G005082F04AtanDown ^ 2) = N3.frac (1224722273033063869009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G005082F04AtanDown ^ 2)) = N3.frac (-1224722273033063869009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1224722273033063869009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G005082F04AtanH4 = N3.frac (1207923774118511213358805) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5ccf70c968601a9f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G005082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-1224722273033063869009 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-111338388457551260819 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G005082F04AtanDown ^ 2)) * q11EdgeS003G005082F04AtanH5) = N3.frac (-111338388457551260819) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-111338388457551260819 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1207923774118511213358805 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G005082F04AtanDown ^ 2)) * q11EdgeS003G005082F04AtanH5)) = N3.frac (1207923774118511213358805) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1207923774118511213358805 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1207923774118511213358805 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G005082F04AtanDown ^ 2)) * q11EdgeS003G005082F04AtanH5)) = q11EdgeS003G005082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G005082F04AtanDown ^ 2) 4 1 q11EdgeS003G005082F04AtanH5 q11EdgeS003G005082F04AtanH4 q11EdgeS003G005082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_4332d971119a6f59 : q11EdgeS003G005082F04AtanH3 = N3.frac (13143159137926102562026875829562996669647335467069) (((63 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G005082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082F04AtanH3_exact : hsum (-q11EdgeS003G005082F04AtanDown ^ 2) 3 3 = q11EdgeS003G005082F04AtanH3 := by
  have hBridge1 : q11EdgeS003G005082F04AtanDown = N3.frac (34996032247) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34996032247 : Int) * (34996032247 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1224722273033063869009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G005082F04AtanDown * q11EdgeS003G005082F04AtanDown) = N3.frac (1224722273033063869009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082F04AtanDown ^ 2) = (q11EdgeS003G005082F04AtanDown * q11EdgeS003G005082F04AtanDown) := pow_two q11EdgeS003G005082F04AtanDown
  have hBridge8 : (q11EdgeS003G005082F04AtanDown ^ 2) = N3.frac (1224722273033063869009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G005082F04AtanDown ^ 2)) = N3.frac (-1224722273033063869009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1224722273033063869009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G005082F04AtanH3 = N3.frac (13143159137926102562026875829562996669647335467069) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4332d971119a6f59
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G005082F04AtanH4 = N3.frac (1207923774118511213358805) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5ccf70c968601a9f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-1224722273033063869009 : Int) * (1207923774118511213358805 : Int) * (((9 * 2 ^ 160 : Nat) : Int) : Int) = (-1479371150289100258041094983364358179436774245 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G005082F04AtanDown ^ 2)) * q11EdgeS003G005082F04AtanH4) = N3.frac (-1479371150289100258041094983364358179436774245) (((9 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 160 : Nat) : Int) + (-1479371150289100258041094983364358179436774245 : Int) * 7) * (((63 * 2 ^ 160 : Nat) : Int) : Int) = (13143159137926102562026875829562996669647335467069 : Int) * 7 * ((9 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G005082F04AtanDown ^ 2)) * q11EdgeS003G005082F04AtanH4)) = N3.frac (13143159137926102562026875829562996669647335467069) (((63 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (13143159137926102562026875829562996669647335467069 : Int) * ((63 * 2 ^ 160 : Nat) : Int) = (13143159137926102562026875829562996669647335467069 : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G005082F04AtanDown ^ 2)) * q11EdgeS003G005082F04AtanH4)) = q11EdgeS003G005082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G005082F04AtanDown ^ 2) 3 2 q11EdgeS003G005082F04AtanH4 q11EdgeS003G005082F04AtanH3 q11EdgeS003G005082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_6347be79be1d03ff : q11EdgeS003G005082F04AtanH2 = N3.frac (111230881482367032061108255002443346948141945033497889436291460435189222783) (((315 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G005082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082F04AtanH2_exact : hsum (-q11EdgeS003G005082F04AtanDown ^ 2) 2 4 = q11EdgeS003G005082F04AtanH2 := by
  have hBridge1 : q11EdgeS003G005082F04AtanDown = N3.frac (34996032247) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34996032247 : Int) * (34996032247 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1224722273033063869009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G005082F04AtanDown * q11EdgeS003G005082F04AtanDown) = N3.frac (1224722273033063869009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082F04AtanDown ^ 2) = (q11EdgeS003G005082F04AtanDown * q11EdgeS003G005082F04AtanDown) := pow_two q11EdgeS003G005082F04AtanDown
  have hBridge8 : (q11EdgeS003G005082F04AtanDown ^ 2) = N3.frac (1224722273033063869009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G005082F04AtanDown ^ 2)) = N3.frac (-1224722273033063869009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1224722273033063869009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G005082F04AtanH2 = N3.frac (111230881482367032061108255002443346948141945033497889436291460435189222783) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6347be79be1d03ff
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G005082F04AtanH3 = N3.frac (13143159137926102562026875829562996669647335467069) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4332d971119a6f59
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-1224722273033063869009 : Int) * (13143159137926102562026875829562996669647335467069 : Int) * (((63 * 2 ^ 240 : Nat) : Int) : Int) = (-16096719734236140527897508872103909797908093933220985073946049249164621 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G005082F04AtanDown ^ 2)) * q11EdgeS003G005082F04AtanH3) = N3.frac (-16096719734236140527897508872103909797908093933220985073946049249164621) (((63 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 240 : Nat) : Int) + (-16096719734236140527897508872103909797908093933220985073946049249164621 : Int) * 5) * (((315 * 2 ^ 240 : Nat) : Int) : Int) = (111230881482367032061108255002443346948141945033497889436291460435189222783 : Int) * 5 * ((63 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G005082F04AtanDown ^ 2)) * q11EdgeS003G005082F04AtanH3)) = N3.frac (111230881482367032061108255002443346948141945033497889436291460435189222783) (((315 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (111230881482367032061108255002443346948141945033497889436291460435189222783 : Int) * ((315 * 2 ^ 240 : Nat) : Int) = (111230881482367032061108255002443346948141945033497889436291460435189222783 : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G005082F04AtanDown ^ 2)) * q11EdgeS003G005082F04AtanH3)) = q11EdgeS003G005082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G005082F04AtanDown ^ 2) 2 3 q11EdgeS003G005082F04AtanH3 q11EdgeS003G005082F04AtanH2 q11EdgeS003G005082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_407bf09adee64c62 : q11EdgeS003G005082F04AtanH1 = N3.frac (224142411833695002767256046183545987410229149475602037342961725202884997187156784204055793497908433) (((315 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G005082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082F04AtanH1_exact : hsum (-q11EdgeS003G005082F04AtanDown ^ 2) 1 5 = q11EdgeS003G005082F04AtanH1 := by
  have hBridge1 : q11EdgeS003G005082F04AtanDown = N3.frac (34996032247) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34996032247 : Int) * (34996032247 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1224722273033063869009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G005082F04AtanDown * q11EdgeS003G005082F04AtanDown) = N3.frac (1224722273033063869009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082F04AtanDown ^ 2) = (q11EdgeS003G005082F04AtanDown * q11EdgeS003G005082F04AtanDown) := pow_two q11EdgeS003G005082F04AtanDown
  have hBridge8 : (q11EdgeS003G005082F04AtanDown ^ 2) = N3.frac (1224722273033063869009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G005082F04AtanDown ^ 2)) = N3.frac (-1224722273033063869009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1224722273033063869009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G005082F04AtanH1 = N3.frac (224142411833695002767256046183545987410229149475602037342961725202884997187156784204055793497908433) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_407bf09adee64c62
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G005082F04AtanH2 = N3.frac (111230881482367032061108255002443346948141945033497889436291460435189222783) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6347be79be1d03ff
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-1224722273033063869009 : Int) * (111230881482367032061108255002443346948141945033497889436291460435189222783 : Int) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (-136226938000555884221232964256984623054825371846503501477643618448074019810473548355225630432047 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G005082F04AtanDown ^ 2)) * q11EdgeS003G005082F04AtanH2) = N3.frac (-136226938000555884221232964256984623054825371846503501477643618448074019810473548355225630432047) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 320 : Nat) : Int) + (-136226938000555884221232964256984623054825371846503501477643618448074019810473548355225630432047 : Int) * 3) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (224142411833695002767256046183545987410229149475602037342961725202884997187156784204055793497908433 : Int) * 3 * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G005082F04AtanDown ^ 2)) * q11EdgeS003G005082F04AtanH2)) = N3.frac (224142411833695002767256046183545987410229149475602037342961725202884997187156784204055793497908433) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (224142411833695002767256046183545987410229149475602037342961725202884997187156784204055793497908433 : Int) * ((315 * 2 ^ 320 : Nat) : Int) = (224142411833695002767256046183545987410229149475602037342961725202884997187156784204055793497908433 : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G005082F04AtanDown ^ 2)) * q11EdgeS003G005082F04AtanH2)) = q11EdgeS003G005082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G005082F04AtanDown ^ 2) 1 4 q11EdgeS003G005082F04AtanH2 q11EdgeS003G005082F04AtanH1 q11EdgeS003G005082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e3399e9b96627c70 : q11EdgeS003G005082F04AtanH0 = N3.frac (813134199393272129684492453443029880550530863494909931076694659558857401022502114201684637090641771284417128564071271960543) (((315 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G005082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082F04AtanH0_exact : hsum (-q11EdgeS003G005082F04AtanDown ^ 2) 0 6 = q11EdgeS003G005082F04AtanH0 := by
  have hBridge1 : q11EdgeS003G005082F04AtanDown = N3.frac (34996032247) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34996032247 : Int) * (34996032247 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1224722273033063869009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G005082F04AtanDown * q11EdgeS003G005082F04AtanDown) = N3.frac (1224722273033063869009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082F04AtanDown ^ 2) = (q11EdgeS003G005082F04AtanDown * q11EdgeS003G005082F04AtanDown) := pow_two q11EdgeS003G005082F04AtanDown
  have hBridge8 : (q11EdgeS003G005082F04AtanDown ^ 2) = N3.frac (1224722273033063869009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G005082F04AtanDown ^ 2)) = N3.frac (-1224722273033063869009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1224722273033063869009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G005082F04AtanH0 = N3.frac (813134199393272129684492453443029880550530863494909931076694659558857401022502114201684637090641771284417128564071271960543) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e3399e9b96627c70
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G005082F04AtanH1 = N3.frac (224142411833695002767256046183545987410229149475602037342961725202884997187156784204055793497908433) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_407bf09adee64c62
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-1224722273033063869009 : Int) * (224142411833695002767256046183545987410229149475602037342961725202884997187156784204055793497908433 : Int) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (-274512204104076057122085737918859863326461246295475464963037751446599912802862106653649192601645617892370607344188452897 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G005082F04AtanDown ^ 2)) * q11EdgeS003G005082F04AtanH1) = N3.frac (-274512204104076057122085737918859863326461246295475464963037751446599912802862106653649192601645617892370607344188452897) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 400 : Nat) : Int) + (-274512204104076057122085737918859863326461246295475464963037751446599912802862106653649192601645617892370607344188452897 : Int) * 1) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (813134199393272129684492453443029880550530863494909931076694659558857401022502114201684637090641771284417128564071271960543 : Int) * 1 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G005082F04AtanDown ^ 2)) * q11EdgeS003G005082F04AtanH1)) = N3.frac (813134199393272129684492453443029880550530863494909931076694659558857401022502114201684637090641771284417128564071271960543) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (813134199393272129684492453443029880550530863494909931076694659558857401022502114201684637090641771284417128564071271960543 : Int) * ((315 * 2 ^ 400 : Nat) : Int) = (813134199393272129684492453443029880550530863494909931076694659558857401022502114201684637090641771284417128564071271960543 : Int) * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G005082F04AtanDown ^ 2)) * q11EdgeS003G005082F04AtanH1)) = q11EdgeS003G005082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G005082F04AtanDown ^ 2) 0 5 q11EdgeS003G005082F04AtanH1 q11EdgeS003G005082F04AtanH0 q11EdgeS003G005082F04AtanH1_exact hBridge33
theorem q11EdgeS003G005082F04AtanP0_exact : (q11EdgeS003G005082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G005082F04AtanP0 := by
  have hBridge1 : q11EdgeS003G005082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G005082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_1baeadaa8d19987e : q11EdgeS003G005082F04AtanP1 = N3.frac (1224722273033063869009) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G005082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082F04AtanP1_exact : (q11EdgeS003G005082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G005082F04AtanP1 := by
  have hBridge1 : q11EdgeS003G005082F04AtanP1 = N3.frac (1224722273033063869009) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1baeadaa8d19987e
  have hBridge2 : q11EdgeS003G005082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G005082F04AtanDown = N3.frac (34996032247) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34996032247 : Int) * (34996032247 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1224722273033063869009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G005082F04AtanDown * q11EdgeS003G005082F04AtanDown) = N3.frac (1224722273033063869009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082F04AtanDown ^ 2) = (q11EdgeS003G005082F04AtanDown * q11EdgeS003G005082F04AtanDown) := pow_two q11EdgeS003G005082F04AtanDown
  have hBridge10 : (q11EdgeS003G005082F04AtanDown ^ 2) = N3.frac (1224722273033063869009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1224722273033063869009 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1224722273033063869009 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G005082F04AtanP0 * (q11EdgeS003G005082F04AtanDown ^ 2)) = N3.frac (1224722273033063869009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1224722273033063869009 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1224722273033063869009 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G005082F04AtanP0 * (q11EdgeS003G005082F04AtanDown ^ 2)) = q11EdgeS003G005082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082F04AtanDown ^ 2) 0 q11EdgeS003G005082F04AtanP0 q11EdgeS003G005082F04AtanP1 q11EdgeS003G005082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_6a1be072c5649764 : q11EdgeS003G005082F04AtanP2 = N3.frac (1499944646063274642614846694347844310642081) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G005082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082F04AtanP2_exact : (q11EdgeS003G005082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G005082F04AtanP2 := by
  have hBridge1 : q11EdgeS003G005082F04AtanP2 = N3.frac (1499944646063274642614846694347844310642081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6a1be072c5649764
  have hBridge2 : q11EdgeS003G005082F04AtanP1 = N3.frac (1224722273033063869009) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1baeadaa8d19987e
  have hBridge3 : q11EdgeS003G005082F04AtanDown = N3.frac (34996032247) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34996032247 : Int) * (34996032247 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1224722273033063869009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G005082F04AtanDown * q11EdgeS003G005082F04AtanDown) = N3.frac (1224722273033063869009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082F04AtanDown ^ 2) = (q11EdgeS003G005082F04AtanDown * q11EdgeS003G005082F04AtanDown) := pow_two q11EdgeS003G005082F04AtanDown
  have hBridge10 : (q11EdgeS003G005082F04AtanDown ^ 2) = N3.frac (1224722273033063869009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1224722273033063869009 : Int) * (1224722273033063869009 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (1499944646063274642614846694347844310642081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G005082F04AtanP1 * (q11EdgeS003G005082F04AtanDown ^ 2)) = N3.frac (1499944646063274642614846694347844310642081) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1499944646063274642614846694347844310642081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (1499944646063274642614846694347844310642081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G005082F04AtanP1 * (q11EdgeS003G005082F04AtanDown ^ 2)) = q11EdgeS003G005082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082F04AtanDown ^ 2) 1 q11EdgeS003G005082F04AtanP1 q11EdgeS003G005082F04AtanP2 q11EdgeS003G005082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ba1a8ca4b10c3880 : q11EdgeS003G005082F04AtanP3 = N3.frac (1837015616350388195424704687357236717120221316738708670867167729) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G005082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082F04AtanP3_exact : (q11EdgeS003G005082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G005082F04AtanP3 := by
  have hBridge1 : q11EdgeS003G005082F04AtanP3 = N3.frac (1837015616350388195424704687357236717120221316738708670867167729) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ba1a8ca4b10c3880
  have hBridge2 : q11EdgeS003G005082F04AtanP2 = N3.frac (1499944646063274642614846694347844310642081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6a1be072c5649764
  have hBridge3 : q11EdgeS003G005082F04AtanDown = N3.frac (34996032247) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34996032247 : Int) * (34996032247 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1224722273033063869009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G005082F04AtanDown * q11EdgeS003G005082F04AtanDown) = N3.frac (1224722273033063869009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082F04AtanDown ^ 2) = (q11EdgeS003G005082F04AtanDown * q11EdgeS003G005082F04AtanDown) := pow_two q11EdgeS003G005082F04AtanDown
  have hBridge10 : (q11EdgeS003G005082F04AtanDown ^ 2) = N3.frac (1224722273033063869009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1499944646063274642614846694347844310642081 : Int) * (1224722273033063869009 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1837015616350388195424704687357236717120221316738708670867167729 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G005082F04AtanP2 * (q11EdgeS003G005082F04AtanDown ^ 2)) = N3.frac (1837015616350388195424704687357236717120221316738708670867167729) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1837015616350388195424704687357236717120221316738708670867167729 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1837015616350388195424704687357236717120221316738708670867167729 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G005082F04AtanP2 * (q11EdgeS003G005082F04AtanDown ^ 2)) = q11EdgeS003G005082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082F04AtanDown ^ 2) 2 q11EdgeS003G005082F04AtanP2 q11EdgeS003G005082F04AtanP3 q11EdgeS003G005082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_01bcb780ab48dc15 : q11EdgeS003G005082F04AtanP4 = N3.frac (2249833941253882238839409158993731644095823438502352415790984704706492545230488010561) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G005082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082F04AtanP4_exact : (q11EdgeS003G005082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G005082F04AtanP4 := by
  have hBridge1 : q11EdgeS003G005082F04AtanP4 = N3.frac (2249833941253882238839409158993731644095823438502352415790984704706492545230488010561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_01bcb780ab48dc15
  have hBridge2 : q11EdgeS003G005082F04AtanP3 = N3.frac (1837015616350388195424704687357236717120221316738708670867167729) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ba1a8ca4b10c3880
  have hBridge3 : q11EdgeS003G005082F04AtanDown = N3.frac (34996032247) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34996032247 : Int) * (34996032247 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1224722273033063869009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G005082F04AtanDown * q11EdgeS003G005082F04AtanDown) = N3.frac (1224722273033063869009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082F04AtanDown ^ 2) = (q11EdgeS003G005082F04AtanDown * q11EdgeS003G005082F04AtanDown) := pow_two q11EdgeS003G005082F04AtanDown
  have hBridge10 : (q11EdgeS003G005082F04AtanDown ^ 2) = N3.frac (1224722273033063869009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1837015616350388195424704687357236717120221316738708670867167729 : Int) * (1224722273033063869009 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (2249833941253882238839409158993731644095823438502352415790984704706492545230488010561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G005082F04AtanP3 * (q11EdgeS003G005082F04AtanDown ^ 2)) = N3.frac (2249833941253882238839409158993731644095823438502352415790984704706492545230488010561) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2249833941253882238839409158993731644095823438502352415790984704706492545230488010561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (2249833941253882238839409158993731644095823438502352415790984704706492545230488010561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G005082F04AtanP3 * (q11EdgeS003G005082F04AtanDown ^ 2)) = q11EdgeS003G005082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082F04AtanDown ^ 2) 3 q11EdgeS003G005082F04AtanP3 q11EdgeS003G005082F04AtanP4 q11EdgeS003G005082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_990bd55f0f5ed623 : q11EdgeS003G005082F04AtanP5 = N3.frac (2755421738479391340351350630737519288528987508741759280929209627870437169251776600500851788447333912604049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G005082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082F04AtanP5_exact : (q11EdgeS003G005082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G005082F04AtanP5 := by
  have hBridge1 : q11EdgeS003G005082F04AtanP5 = N3.frac (2755421738479391340351350630737519288528987508741759280929209627870437169251776600500851788447333912604049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_990bd55f0f5ed623
  have hBridge2 : q11EdgeS003G005082F04AtanP4 = N3.frac (2249833941253882238839409158993731644095823438502352415790984704706492545230488010561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_01bcb780ab48dc15
  have hBridge3 : q11EdgeS003G005082F04AtanDown = N3.frac (34996032247) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34996032247 : Int) * (34996032247 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1224722273033063869009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G005082F04AtanDown * q11EdgeS003G005082F04AtanDown) = N3.frac (1224722273033063869009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082F04AtanDown ^ 2) = (q11EdgeS003G005082F04AtanDown * q11EdgeS003G005082F04AtanDown) := pow_two q11EdgeS003G005082F04AtanDown
  have hBridge10 : (q11EdgeS003G005082F04AtanDown ^ 2) = N3.frac (1224722273033063869009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2249833941253882238839409158993731644095823438502352415790984704706492545230488010561 : Int) * (1224722273033063869009 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (2755421738479391340351350630737519288528987508741759280929209627870437169251776600500851788447333912604049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G005082F04AtanP4 * (q11EdgeS003G005082F04AtanDown ^ 2)) = N3.frac (2755421738479391340351350630737519288528987508741759280929209627870437169251776600500851788447333912604049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2755421738479391340351350630737519288528987508741759280929209627870437169251776600500851788447333912604049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (2755421738479391340351350630737519288528987508741759280929209627870437169251776600500851788447333912604049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G005082F04AtanP4 * (q11EdgeS003G005082F04AtanDown ^ 2)) = q11EdgeS003G005082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082F04AtanDown ^ 2) 4 q11EdgeS003G005082F04AtanP4 q11EdgeS003G005082F04AtanP5 q11EdgeS003G005082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_618b177500e0affa : q11EdgeS003G005082F04AtanP6 = N3.frac (3374626374715196629437256413220264282719499274912348115846901938811819378367531317641321644842825417560560268265000730219017441) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G005082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082F04AtanP6_exact : (q11EdgeS003G005082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G005082F04AtanP6 := by
  have hBridge1 : q11EdgeS003G005082F04AtanP6 = N3.frac (3374626374715196629437256413220264282719499274912348115846901938811819378367531317641321644842825417560560268265000730219017441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_618b177500e0affa
  have hBridge2 : q11EdgeS003G005082F04AtanP5 = N3.frac (2755421738479391340351350630737519288528987508741759280929209627870437169251776600500851788447333912604049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_990bd55f0f5ed623
  have hBridge3 : q11EdgeS003G005082F04AtanDown = N3.frac (34996032247) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34996032247 : Int) * (34996032247 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1224722273033063869009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G005082F04AtanDown * q11EdgeS003G005082F04AtanDown) = N3.frac (1224722273033063869009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082F04AtanDown ^ 2) = (q11EdgeS003G005082F04AtanDown * q11EdgeS003G005082F04AtanDown) := pow_two q11EdgeS003G005082F04AtanDown
  have hBridge10 : (q11EdgeS003G005082F04AtanDown ^ 2) = N3.frac (1224722273033063869009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2755421738479391340351350630737519288528987508741759280929209627870437169251776600500851788447333912604049 : Int) * (1224722273033063869009 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (3374626374715196629437256413220264282719499274912348115846901938811819378367531317641321644842825417560560268265000730219017441 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G005082F04AtanP5 * (q11EdgeS003G005082F04AtanDown ^ 2)) = N3.frac (3374626374715196629437256413220264282719499274912348115846901938811819378367531317641321644842825417560560268265000730219017441) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3374626374715196629437256413220264282719499274912348115846901938811819378367531317641321644842825417560560268265000730219017441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (3374626374715196629437256413220264282719499274912348115846901938811819378367531317641321644842825417560560268265000730219017441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G005082F04AtanP5 * (q11EdgeS003G005082F04AtanDown ^ 2)) = q11EdgeS003G005082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082F04AtanDown ^ 2) 5 q11EdgeS003G005082F04AtanP5 q11EdgeS003G005082F04AtanP6 q11EdgeS003G005082F04AtanP5_exact hBridge19
def q11EdgeS003G005082F04AtanSeries : QI := ⟨((447222907556547742154651349828209510332715023299950941738423886379768895941487077840605071949001597155521694920225644499914577804849066963955329418404428977843 : Rat) / (4095 * 2 ^ 520)), ((447222907569331302542597414077316278800099158309157724482342713775268304930373734449466320816350711379840292667574853505367320476466956290982682441605281802573 : Rat) / (4095 * 2 ^ 520))⟩
def q11EdgeS003G005082F04AtanShifted : QI := ⟨((447222907556547742154651349828209510332715023299950941738423886379768895941487077840605071949001597155521694920225644499914577804849066963955329418404428977843 : Rat) / (4095 * 2 ^ 520)), ((447222907569331302542597414077316278800099158309157724482342713775268304930373734449466320816350711379840292667574853505367320476466956290982682441605281802573 : Rat) / (4095 * 2 ^ 520))⟩
def q11EdgeS003G005082F04AtanPositive : QI := ⟨((412585772322497447552186417951541209579695404541040079384425115686247930867333266729724340218931914190026531524019977699078585144490162064873405701385538511924198206000843687 : Rat) / (78105926513671875 * 2 ^ 520)), ((412585772322741274617811120982979920468071856880971615978924983531415405578132721919854063714556124892120100365355672012357409257563285512504905742877007932657864179943224409 : Rat) / (78105926513671875 * 2 ^ 520))⟩
def q11EdgeS003G005082F04AtanValue : QI := ⟨((846062302261 : Rat) / 549755813888), ((423031151131 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_0056d841497f1406 : q11EdgeS003G005082F04AtanSeries.lo = N3.frac (447222907556547742154651349828209510332715023299950941738423886379768895941487077840605071949001597155521694920225644499914577804849066963955329418404428977843) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G005082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1608ec83a8f2d5d9 : q11EdgeS003G005082F04AtanSeries.hi = N3.frac (447222907569331302542597414077316278800099158309157724482342713775268304930373734449466320816350711379840292667574853505367320476466956290982682441605281802573) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G005082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082F04AtanSeries_exact : atser q11EdgeS003G005082F04AtanRatio = q11EdgeS003G005082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G005082F04AtanRatio q11EdgeS003G005082F04AtanDown q11EdgeS003G005082F04AtanUp q11EdgeS003G005082F04AtanH0 q11EdgeS003G005082F04AtanP6 q11EdgeS003G005082F04AtanSeries
    q11EdgeS003G005082F04AtanDown_exact q11EdgeS003G005082F04AtanUp_exact q11EdgeS003G005082F04AtanH0_exact q11EdgeS003G005082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G005082F04AtanDown = N3.frac (34996032247) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G005082F04AtanUp = N3.frac (4374504031) (137438953472) := rfl
  have hBridge6 : q11EdgeS003G005082F04AtanH0 = N3.frac (813134199393272129684492453443029880550530863494909931076694659558857401022502114201684637090641771284417128564071271960543) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e3399e9b96627c70
  have hBridge7 : q11EdgeS003G005082F04AtanP6 = N3.frac (3374626374715196629437256413220264282719499274912348115846901938811819378367531317641321644842825417560560268265000730219017441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_618b177500e0affa
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (34996032247 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34996032247 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G005082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (34996032247 : Int) * (813134199393272129684492453443029880550530863494909931076694659558857401022502114201684637090641771284417128564071271960543 : Int) * (((315 * 2 ^ 440 : Nat) : Int) : Int) = (28456470663105479285284863836520419877130936211836623068320553736094460400658094761227832221348591689794660439827383039137469739630121 : Int) * 1099511627776 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G005082F04AtanDown * q11EdgeS003G005082F04AtanH0) = N3.frac (28456470663105479285284863836520419877130936211836623068320553736094460400658094761227832221348591689794660439827383039137469739630121) (((315 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (34996032247 : Int) * (3374626374715196629437256413220264282719499274912348115846901938811819378367531317641321644842825417560560268265000730219017441 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (118098533431109726684731934900263925951913921480525652760667871965705251830089620209958092262618599559540607223588936296223281737891419927 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G005082F04AtanDown * q11EdgeS003G005082F04AtanP6) = N3.frac (118098533431109726684731934900263925951913921480525652760667871965705251830089620209958092262618599559540607223588936296223281737891419927) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (118098533431109726684731934900263925951913921480525652760667871965705251830089620209958092262618599559540607223588936296223281737891419927 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (118098533431109726684731934900263925951913921480525652760667871965705251830089620209958092262618599559540607223588936296223281737891419927 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G005082F04AtanDown * q11EdgeS003G005082F04AtanP6) / (13 : Rat)) = N3.frac (118098533431109726684731934900263925951913921480525652760667871965705251830089620209958092262618599559540607223588936296223281737891419927) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : ((28456470663105479285284863836520419877130936211836623068320553736094460400658094761227832221348591689794660439827383039137469739630121 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (118098533431109726684731934900263925951913921480525652760667871965705251830089620209958092262618599559540607223588936296223281737891419927 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (447222907556547742154651349828209510332715023299950941738423886379768895941487077840605071949001597155521694920225644499914577804849066963955329418404428977843 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G005082F04AtanDown * q11EdgeS003G005082F04AtanH0) - ((q11EdgeS003G005082F04AtanDown * q11EdgeS003G005082F04AtanP6) / (13 : Rat))) = N3.frac (447222907556547742154651349828209510332715023299950941738423886379768895941487077840605071949001597155521694920225644499914577804849066963955329418404428977843) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt37 : ((28456470663105479285284863836520419877130936211836623068320553736094460400658094761227832221348591689794660439827383039137469739630121 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (118098533431109726684731934900263925951913921480525652760667871965705251830089620209958092262618599559540607223588936296223281737891419927 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (447222907556547742229053425889808638144096142287117215088129656912500057180707837178999380601958057887795293045675362222425160355710096830575996913276023531853 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G005082F04AtanDown * q11EdgeS003G005082F04AtanH0) + ((q11EdgeS003G005082F04AtanDown * q11EdgeS003G005082F04AtanP6) / (13 : Rat))) = N3.frac (447222907556547742229053425889808638144096142287117215088129656912500057180707837178999380601958057887795293045675362222425160355710096830575996913276023531853) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((4374504031 : Int) * 1099511627776 - (34996032247 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G005082F04AtanUp - q11EdgeS003G005082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt47 : ((447222907556547742229053425889808638144096142287117215088129656912500057180707837178999380601958057887795293045675362222425160355710096830575996913276023531853 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 520 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (447222907569331302542597414077316278800099158309157724482342713775268304930373734449466320816350711379840292667574853505367320476466956290982682441605281802573 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G005082F04AtanDown * q11EdgeS003G005082F04AtanH0) + ((q11EdgeS003G005082F04AtanDown * q11EdgeS003G005082F04AtanP6) / (13 : Rat))) + (q11EdgeS003G005082F04AtanUp - q11EdgeS003G005082F04AtanDown)) = N3.frac (447222907569331302542597414077316278800099158309157724482342713775268304930373734449466320816350711379840292667574853505367320476466956290982682441605281802573) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G005082F04AtanSeries.lo = N3.frac (447222907556547742154651349828209510332715023299950941738423886379768895941487077840605071949001597155521694920225644499914577804849066963955329418404428977843) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0056d841497f1406
  have hBridge52 : q11EdgeS003G005082F04AtanSeries.hi = N3.frac (447222907569331302542597414077316278800099158309157724482342713775268304930373734449466320816350711379840292667574853505367320476466956290982682441605281802573) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1608ec83a8f2d5d9
  have hInt53 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt54 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (447222907556547742154651349828209510332715023299950941738423886379768895941487077840605071949001597155521694920225644499914577804849066963955329418404428977843 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (447222907556547742154651349828209510332715023299950941738423886379768895941487077840605071949001597155521694920225644499914577804849066963955329418404428977843 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G005082F04AtanDown * q11EdgeS003G005082F04AtanH0) - ((q11EdgeS003G005082F04AtanDown * q11EdgeS003G005082F04AtanP6) / (13 : Rat))) = q11EdgeS003G005082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt58 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (447222907569331302542597414077316278800099158309157724482342713775268304930373734449466320816350711379840292667574853505367320476466956290982682441605281802573 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (447222907569331302542597414077316278800099158309157724482342713775268304930373734449466320816350711379840292667574853505367320476466956290982682441605281802573 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G005082F04AtanDown * q11EdgeS003G005082F04AtanH0) + ((q11EdgeS003G005082F04AtanDown * q11EdgeS003G005082F04AtanP6) / (13 : Rat))) + (q11EdgeS003G005082F04AtanUp - q11EdgeS003G005082F04AtanDown)) = q11EdgeS003G005082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_dd6775aeb17e59b7 : q11EdgeS003G005082F04AtanShifted.lo = N3.frac (447222907556547742154651349828209510332715023299950941738423886379768895941487077840605071949001597155521694920225644499914577804849066963955329418404428977843) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G005082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_002c796eec78a3fc : q11EdgeS003G005082F04AtanShifted.hi = N3.frac (447222907569331302542597414077316278800099158309157724482342713775268304930373734449466320816350711379840292667574853505367320476466956290982682441605281802573) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G005082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082F04AtanShifted_exact : atanS q11EdgeS003G005082F04AtanReduced = q11EdgeS003G005082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G005082F04AtanReduced q11EdgeS003G005082F04AtanRatio q11EdgeS003G005082F04AtanIndex q11EdgeS003G005082F04AtanSeries q11EdgeS003G005082F04AtanShifted
    q11EdgeS003G005082F04AtanIndex_exact q11EdgeS003G005082F04AtanRatio_exact q11EdgeS003G005082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G005082F04AtanSeries.lo = N3.frac (447222907556547742154651349828209510332715023299950941738423886379768895941487077840605071949001597155521694920225644499914577804849066963955329418404428977843) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0056d841497f1406
  have hBridge5 : q11EdgeS003G005082F04AtanSeries.hi = N3.frac (447222907569331302542597414077316278800099158309157724482342713775268304930373734449466320816350711379840292667574853505367320476466956290982682441605281802573) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1608ec83a8f2d5d9
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt8 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt9 : ((0 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (447222907556547742154651349828209510332715023299950941738423886379768895941487077840605071949001597155521694920225644499914577804849066963955329418404428977843 : Int) * 1) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (447222907556547742154651349828209510332715023299950941738423886379768895941487077840605071949001597155521694920225644499914577804849066963955329418404428977843 : Int) * 1 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G005082F04AtanSeries.lo) = N3.frac (447222907556547742154651349828209510332715023299950941738423886379768895941487077840605071949001597155521694920225644499914577804849066963955329418404428977843) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt13 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt14 : ((0 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (447222907569331302542597414077316278800099158309157724482342713775268304930373734449466320816350711379840292667574853505367320476466956290982682441605281802573 : Int) * 1) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (447222907569331302542597414077316278800099158309157724482342713775268304930373734449466320816350711379840292667574853505367320476466956290982682441605281802573 : Int) * 1 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G005082F04AtanSeries.hi) = N3.frac (447222907569331302542597414077316278800099158309157724482342713775268304930373734449466320816350711379840292667574853505367320476466956290982682441605281802573) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G005082F04AtanShifted.lo = N3.frac (447222907556547742154651349828209510332715023299950941738423886379768895941487077840605071949001597155521694920225644499914577804849066963955329418404428977843) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dd6775aeb17e59b7
  have hBridge17 : q11EdgeS003G005082F04AtanShifted.hi = N3.frac (447222907569331302542597414077316278800099158309157724482342713775268304930373734449466320816350711379840292667574853505367320476466956290982682441605281802573) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_002c796eec78a3fc
  have hInt18 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt19 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt20 : (447222907556547742154651349828209510332715023299950941738423886379768895941487077840605071949001597155521694920225644499914577804849066963955329418404428977843 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (447222907556547742154651349828209510332715023299950941738423886379768895941487077840605071949001597155521694920225644499914577804849066963955329418404428977843 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G005082F04AtanSeries.lo) = q11EdgeS003G005082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt23 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt24 : (447222907569331302542597414077316278800099158309157724482342713775268304930373734449466320816350711379840292667574853505367320476466956290982682441605281802573 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (447222907569331302542597414077316278800099158309157724482342713775268304930373734449466320816350711379840292667574853505367320476466956290982682441605281802573 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G005082F04AtanSeries.hi) = q11EdgeS003G005082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G005082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_f859c32ecf4c600d : q11EdgeS003G005082F04AtanPositive.lo = N3.frac (412585772322497447552186417951541209579695404541040079384425115686247930867333266729724340218931914190026531524019977699078585144490162064873405701385538511924198206000843687) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G005082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f9f40b2894f016a0 : q11EdgeS003G005082F04AtanPositive.hi = N3.frac (412585772322741274617811120982979920468071856880971615978924983531415405578132721919854063714556124892120100365355672012357409257563285512504905742877007932657864179943224409) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G005082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082F04AtanPositive_exact : atanP q11EdgeS003G005082F04AtanMagnitude = q11EdgeS003G005082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G005082F04AtanMagnitude q11EdgeS003G005082F04AtanReduced q11EdgeS003G005082F04AtanShifted q11EdgeS003G005082F04AtanPositive
    q11EdgeS003G005082F04AtanReduced_exact q11EdgeS003G005082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G005082F04AtanMagnitude = N3.frac (347347659546511587989) (11055626505000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (11055626505000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11055626504999999999 rfl
  have hInt7 : (1 : Int) * 11055626505000000000 < (347347659546511587989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 336292033041511587988 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G005082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G005082F04AtanShifted.lo = N3.frac (447222907556547742154651349828209510332715023299950941738423886379768895941487077840605071949001597155521694920225644499914577804849066963955329418404428977843) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dd6775aeb17e59b7
  have hBridge24 : q11EdgeS003G005082F04AtanShifted.hi = N3.frac (447222907569331302542597414077316278800099158309157724482342713775268304930373734449466320816350711379840292667574853505367320476466956290982682441605281802573) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_002c796eec78a3fc
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt33 : ((157079632679489661923 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) - (447222907569331302542597414077316278800099158309157724482342713775268304930373734449466320816350711379840292667574853505367320476466956290982682441605281802573 : Int) * 100000000000000000000) * (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) = (412585772322497447552186417951541209579695404541040079384425115686247930867333266729724340218931914190026531524019977699078585144490162064873405701385538511924198206000843687 : Int) * 100000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G005082F04AtanShifted.hi) = N3.frac (412585772322497447552186417951541209579695404541040079384425115686247930867333266729724340218931914190026531524019977699078585144490162064873405701385538511924198206000843687) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt42 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt43 : ((314159265358979323847 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) - (447222907556547742154651349828209510332715023299950941738423886379768895941487077840605071949001597155521694920225644499914577804849066963955329418404428977843 : Int) * 200000000000000000000) * (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) = (412585772322741274617811120982979920468071856880971615978924983531415405578132721919854063714556124892120100365355672012357409257563285512504905742877007932657864179943224409 : Int) * 200000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G005082F04AtanShifted.lo) = N3.frac (412585772322741274617811120982979920468071856880971615978924983531415405578132721919854063714556124892120100365355672012357409257563285512504905742877007932657864179943224409) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G005082F04AtanPositive.lo = N3.frac (412585772322497447552186417951541209579695404541040079384425115686247930867333266729724340218931914190026531524019977699078585144490162064873405701385538511924198206000843687) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f859c32ecf4c600d
  have hBridge46 : q11EdgeS003G005082F04AtanPositive.hi = N3.frac (412585772322741274617811120982979920468071856880971615978924983531415405578132721919854063714556124892120100365355672012357409257563285512504905742877007932657864179943224409) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f9f40b2894f016a0
  have hInt47 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt48 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt49 : (412585772322497447552186417951541209579695404541040079384425115686247930867333266729724340218931914190026531524019977699078585144490162064873405701385538511924198206000843687 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) = (412585772322497447552186417951541209579695404541040079384425115686247930867333266729724340218931914190026531524019977699078585144490162064873405701385538511924198206000843687 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G005082F04AtanShifted.hi) = q11EdgeS003G005082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt52 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt53 : (412585772322741274617811120982979920468071856880971615978924983531415405578132721919854063714556124892120100365355672012357409257563285512504905742877007932657864179943224409 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) = (412585772322741274617811120982979920468071856880971615978924983531415405578132721919854063714556124892120100365355672012357409257563285512504905742877007932657864179943224409 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G005082F04AtanShifted.lo) = q11EdgeS003G005082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G005082F04AtanValue_exact : atanI q11EdgeS003G005082F04AtanArgument = q11EdgeS003G005082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G005082F04AtanArgument q11EdgeS003G005082F04AtanMagnitude q11EdgeS003G005082F04AtanPositive q11EdgeS003G005082F04AtanValue
    q11EdgeS003G005082F04AtanMagnitude_exact q11EdgeS003G005082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G005082F04AtanArgument = N3.frac (347347659546511587989) (11055626505000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (11055626505000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11055626504999999999 rfl
  have hInt7 : (0 : Int) * 11055626505000000000 ≤ (347347659546511587989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 347347659546511587989 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G005082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G005082F04AtanPositive.lo = N3.frac (412585772322497447552186417951541209579695404541040079384425115686247930867333266729724340218931914190026531524019977699078585144490162064873405701385538511924198206000843687) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f859c32ecf4c600d
  have hBridge10 : q11EdgeS003G005082F04AtanPositive.hi = N3.frac (412585772322741274617811120982979920468071856880971615978924983531415405578132721919854063714556124892120100365355672012357409257563285512504905742877007932657864179943224409) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f9f40b2894f016a0
  have hInt11 : 0 < ((78105926513671875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt12 : (1692124604522 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) ≤ (412585772322497447552186417951541209579695404541040079384425115686247930867333266729724340218931914190026531524019977699078585144490162064873405701385538511924198206000843687 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 62890362788962497574923398595903885516996077624560310001758716571772920314667850981919360585497017268033454936702259068639472944268634344642510074809478603646613522703450112 rfl
  have hInt13 : (412585772322497447552186417951541209579695404541040079384425115686247930867333266729724340218931914190026531524019977699078585144490162064873405701385538511924198206000843687 : Int) * 1099511627776 < ((1692124604522 : Int)+1) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 205200327997731521579156837574276485049546905946366696256922846475300437610874995063020459975994533202624164493344910747015420366839379346425096334760415796353386477296549887 rfl
  have hBridge14 : (rdn q11EdgeS003G005082F04AtanPositive.lo) = N3.frac (1692124604522) 1099511627776 := root129_rdn_cert (1692124604522 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((78105926513671875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt16 : ((1692124604524 : Int)-1) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) < (412585772322741274617811120982979920468071856880971615978924983531415405578132721919854063714556124892120100365355672012357409257563285512504905742877007932657864179943224409 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 62890365823131282834621874483571665096660979469094646800048808127123384782628854211548262278105154595499363951001481569214023255064323086471985274240463376898041201645584383 rfl
  have hInt17 : (412585772322741274617811120982979920468071856880971615978924983531415405578132721919854063714556124892120100365355672012357409257563285512504905742877007932657864179943224409 : Int) * 1099511627776 ≤ (1692124604524 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 205200324963562736319458361686608705469882004101832359458632754919949973142913991833391558283386395875158255479045688246440870056043690604595621135329431023101958798354415616 rfl
  have hBridge18 : (rup q11EdgeS003G005082F04AtanPositive.hi) = N3.frac (1692124604524) 1099511627776 := root129_rup_cert (1692124604524 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G005082F04AtanValue.lo = N3.frac (846062302261) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G005082F04AtanValue.hi = N3.frac (423031151131) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1692124604522 : Int) * 549755813888 = (846062302261 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G005082F04AtanPositive.lo) = q11EdgeS003G005082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1692124604524 : Int) * 274877906944 = (423031151131 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G005082F04AtanPositive.hi) = q11EdgeS003G005082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G005082F04 : EV := ⟨⟨((7405097395665 : Rat) / 1099511627776), ((7405097395945 : Rat) / 1099511627776)⟩, ⟨((2121540275503 : Rat) / 1099511627776), ((4243080551087 : Rat) / 2199023255552)⟩, ⟨((846062302261 : Rat) / 549755813888), ((423031151131 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS003G005082F04AtU_exact : edge q11EdgeS003G005082F04U q11EdgeS003G005082Y = q11EdgeS003G005082F04 := by
  refine q11Edge082_exact q11EdgeS003G005082F04U q11EdgeS003G005082Y q11EdgeS003G005082F04LogArgument q11EdgeS003G005082F04AtanArgument q11EdgeS003G005082F04LogValue q11EdgeS003G005082F04AtanValue q11EdgeS003G005082F04
    q11EdgeS003G005082F04LogArgument_exact q11EdgeS003G005082F04AtanArgument_exact q11EdgeS003G005082F04LogValue_exact q11EdgeS003G005082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G005082F04U = N3.frac (347347659546511587989) (50466150063568805000) := rfl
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
  have hInt18 : (0 : Int) * 50466150063568805000 ≤ (347347659546511587989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 347347659546511587989 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G005082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (10093230012713761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10093230012713760 rfl
  have hInt22 : (0 : Int) * 10093230012713761 ≤ (2211125301000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2211125301000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G005082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G005082F04LogValue.lo = N3.frac (2121540275503) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G005082F04LogValue.hi = N3.frac (4243080551087) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2121540275503 : Int) * (1099511627776 : Int) = (2121540275503 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082F04LogValue.lo) = N3.frac (2121540275503) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (4243080551087 : Int) * (2199023255552 : Int) = (4243080551087 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082F04LogValue.hi) = N3.frac (4243080551087) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G005082F04AtanValue.lo = N3.frac (846062302261) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G005082F04AtanValue.hi = N3.frac (423031151131) (274877906944) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2121540275503 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1022028647727 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082F04LogValue.lo) - (1 : Rat)) = N3.frac (1022028647727) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (50466150063568805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1913383407033876643493969920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (347347659546511587989 : Int) * (1022028647727 : Int) * (1913383407033876643493969920000 : Int) = (12241353750946883459742518805207 : Int) * 50466150063568805000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G005082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082F04LogValue.lo) - (1 : Rat))) = N3.frac (12241353750946883459742518805207) (1913383407033876643493969920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (10093230012713761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (86700185631222535408320512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2211125301000000 : Int) * (846062302261 : Int) * (86700185631222535408320512 : Int) = (29230465042993853211890625 : Int) * 10093230012713761 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G005082Y * q11EdgeS003G005082F04AtanValue.lo) = N3.frac (29230465042993853211890625) (86700185631222535408320512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1913383407033876643493969920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (86700185631222535408320512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (55488118803982422661325127680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((12241353750946883459742518805207 : Int) * 86700185631222535408320512 + (29230465042993853211890625 : Int) * 1913383407033876643493969920000) * (55488118803982422661325127680000 : Int) = (373706756404975686388143045351003 : Int) * 1913383407033876643493969920000 * 86700185631222535408320512 := rfl
  have hBridge57 : ((q11EdgeS003G005082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G005082Y * q11EdgeS003G005082F04AtanValue.lo)) = N3.frac (373706756404975686388143045351003) (55488118803982422661325127680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((4243080551087 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2044057295535 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082F04LogValue.hi) - (1 : Rat)) = N3.frac (2044057295535) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (50466150063568805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (22195247521592969064530051072000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (347347659546511587989 : Int) * (2044057295535 : Int) * (22195247521592969064530051072000 : Int) = (141999703516610880217666705865823 : Int) * 50466150063568805000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G005082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082F04LogValue.hi) - (1 : Rat))) = N3.frac (141999703516610880217666705865823) (22195247521592969064530051072000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (10093230012713761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (43350092815611267704160256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2211125301000000 : Int) * (423031151131 : Int) * (43350092815611267704160256 : Int) = (14615232521514201022359375 : Int) * 10093230012713761 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS003G005082Y * q11EdgeS003G005082F04AtanValue.hi) = N3.frac (14615232521514201022359375) (43350092815611267704160256) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (22195247521592969064530051072000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (43350092815611267704160256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (22195247521592969064530051072000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((141999703516610880217666705865823 : Int) * 43350092815611267704160256 + (14615232521514201022359375 : Int) * 22195247521592969064530051072000) * (22195247521592969064530051072000 : Int) = (149482702567626151141114705865823 : Int) * 22195247521592969064530051072000 * 43350092815611267704160256 := rfl
  have hBridge77 : ((q11EdgeS003G005082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G005082Y * q11EdgeS003G005082F04AtanValue.hi)) = N3.frac (149482702567626151141114705865823) (22195247521592969064530051072000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (55488118803982422661325127680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7405097395665 : Int) * 55488118803982422661325127680000 ≤ (373706756404975686388143045351003 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3578126514064638823494297059328 rfl
  have hInt80 : (373706756404975686388143045351003 : Int) * 1099511627776 < ((7405097395665 : Int)+1) * 55488118803982422661325127680000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51909992289917783837830830620671 rfl
  have hBridge81 : (rdn ((q11EdgeS003G005082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G005082Y * q11EdgeS003G005082F04AtanValue.lo))) = N3.frac (7405097395665) 1099511627776 := root129_rdn_cert (7405097395665 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (22195247521592969064530051072000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7405097395945 : Int)-1) * 22195247521592969064530051072000 < (149482702567626151141114705865823 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5669030941999236261976523931647 rfl
  have hInt84 : (149482702567626151141114705865823 : Int) * 1099511627776 ≤ (7405097395945 : Int) * 22195247521592969064530051072000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16526216579593732802553527140352 rfl
  have hBridge85 : (rup ((q11EdgeS003G005082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G005082Y * q11EdgeS003G005082F04AtanValue.hi))) = N3.frac (7405097395945) 1099511627776 := root129_rup_cert (7405097395945 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G005082F04.g.lo = N3.frac (7405097395665) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7405097395665 : Int) * 1099511627776 = (7405097395665 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G005082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G005082Y * q11EdgeS003G005082F04AtanValue.lo))) = q11EdgeS003G005082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G005082F04.g.hi = N3.frac (7405097395945) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7405097395945 : Int) * 1099511627776 = (7405097395945 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G005082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G005082Y * q11EdgeS003G005082F04AtanValue.hi))) = q11EdgeS003G005082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G005082F04.l.lo = N3.frac (2121540275503) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2121540275503 : Int) * 1099511627776 = (2121540275503 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082F04LogValue.lo) = q11EdgeS003G005082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G005082F04.l.hi = N3.frac (4243080551087) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (4243080551087 : Int) * 2199023255552 = (4243080551087 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082F04LogValue.hi) = q11EdgeS003G005082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G005082F04.a.lo = N3.frac (846062302261) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (846062302261 : Int) * 549755813888 = (846062302261 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G005082F04AtanValue.lo = q11EdgeS003G005082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G005082F04.a.hi = N3.frac (423031151131) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (423031151131 : Int) * 274877906944 = (423031151131 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS003G005082F04AtanValue.hi = q11EdgeS003G005082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G005082F04_exact : edge (q11EdgeS003G005082X + frequencyEdge 4) q11EdgeS003G005082Y = q11EdgeS003G005082F04 := by
  rw [q11EdgeS003G005082F04U_exact]
  exact q11EdgeS003G005082F04AtU_exact

end Li2Lean.P0.Q11Data
end
