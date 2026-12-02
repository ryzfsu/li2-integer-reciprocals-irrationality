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
def q11EdgeS003G005082F03U : Rat := ((296881509482942782989 : Rat) / 50466150063568805000)
def q11EdgeS003G005082F03LogArgument : Rat := ((88260857550288704097126432443160347774121 : Rat) / 2546832302238645700942492969128025000000)
def q11EdgeS003G005082F03AtanArgument : Rat := ((98960503160980927663 : Rat) / 3685208835000000000)
theorem q11EdgeS003G005082F03U_exact : q11EdgeS003G005082X + frequencyEdge 3 = q11EdgeS003G005082F03U := by
  have hBridge1 : q11EdgeS003G005082X = N3.frac (120249984260451965489) (50466150063568805000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (50466150063568805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (50466150063568805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((120249984260451965489 : Int) * 2 + (7 : Int) * 50466150063568805000) * (50466150063568805000 : Int) = (296881509482942782989 : Int) * 50466150063568805000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G005082X + frequencyEdge 3) = N3.frac (296881509482942782989) (50466150063568805000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G005082F03U = N3.frac (296881509482942782989) (50466150063568805000) := rfl
  have hInt9 : (50466150063568805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (50466150063568805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (296881509482942782989 : Int) * 50466150063568805000 = (296881509482942782989 : Int) * 50466150063568805000 := rfl
  have hBridge12 : (q11EdgeS003G005082X + frequencyEdge 3) = q11EdgeS003G005082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G005082F03LogArgument_exact : q11EdgeS003G005082F03U ^ 2 + q11EdgeS003G005082Y ^ 2 = q11EdgeS003G005082F03LogArgument := by
  have hBridge1 : q11EdgeS003G005082F03U = N3.frac (296881509482942782989) (50466150063568805000) := rfl
  have hInt2 : (50466150063568805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (50466150063568805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2546832302238645700942492969128025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (296881509482942782989 : Int) * (296881509482942782989 : Int) * (2546832302238645700942492969128025000000 : Int) = (88138630672870645582101432443160347774121 : Int) * 50466150063568805000 * 50466150063568805000 := rfl
  have hBridge6 : (q11EdgeS003G005082F03U * q11EdgeS003G005082F03U) = N3.frac (88138630672870645582101432443160347774121) (2546832302238645700942492969128025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082F03U ^ 2) = (q11EdgeS003G005082F03U * q11EdgeS003G005082F03U) := pow_two q11EdgeS003G005082F03U
  have hBridge8 : (q11EdgeS003G005082F03U ^ 2) = N3.frac (88138630672870645582101432443160347774121) (2546832302238645700942492969128025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((88138630672870645582101432443160347774121 : Int) * 101873292089545828037699718765121 + (4889075096722340601000000000000 : Int) * 2546832302238645700942492969128025000000) * (2546832302238645700942492969128025000000 : Int) = (88260857550288704097126432443160347774121 : Int) * 2546832302238645700942492969128025000000 * 101873292089545828037699718765121 := rfl
  have hBridge21 : ((q11EdgeS003G005082F03U ^ 2) + (q11EdgeS003G005082Y ^ 2)) = N3.frac (88260857550288704097126432443160347774121) (2546832302238645700942492969128025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G005082F03LogArgument = N3.frac (88260857550288704097126432443160347774121) (2546832302238645700942492969128025000000) := rfl
  have hInt23 : (2546832302238645700942492969128025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2546832302238645700942492969128025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (88260857550288704097126432443160347774121 : Int) * 2546832302238645700942492969128025000000 = (88260857550288704097126432443160347774121 : Int) * 2546832302238645700942492969128025000000 := rfl
  have hBridge26 : ((q11EdgeS003G005082F03U ^ 2) + (q11EdgeS003G005082Y ^ 2)) = q11EdgeS003G005082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G005082F03AtanArgument_exact : q11EdgeS003G005082F03U / q11EdgeS003G005082Y = q11EdgeS003G005082F03AtanArgument := by
  have hBridge1 : q11EdgeS003G005082F03U = N3.frac (296881509482942782989) (50466150063568805000) := rfl
  have hBridge2 : q11EdgeS003G005082Y = N3.frac (2211125301000000) (10093230012713761) := rfl
  have hInt3 : (50466150063568805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (10093230012713761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3685208835000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2211125301000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (296881509482942782989 : Int) * 10093230012713761 * (3685208835000000000 : Int) = (98960503160980927663 : Int) * 50466150063568805000 * (2211125301000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G005082F03U / q11EdgeS003G005082Y) = N3.frac (98960503160980927663) (3685208835000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G005082F03AtanArgument = N3.frac (98960503160980927663) (3685208835000000000) := rfl
  have hInt10 : (3685208835000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3685208835000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (98960503160980927663 : Int) * 3685208835000000000 = (98960503160980927663 : Int) * 3685208835000000000 := rfl
  have hBridge13 : (q11EdgeS003G005082F03U / q11EdgeS003G005082Y) = q11EdgeS003G005082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G005082F03LogK : Int := 5
def q11EdgeS003G005082F03LogDown : Rat := ((595370957659 : Rat) / 549755813888)
def q11EdgeS003G005082F03LogUp : Rat := ((1190741915319 : Rat) / 1099511627776)
def q11EdgeS003G005082F03LogY : Rat := ((45615143771 : Rat) / 1145126771547)
theorem q11EdgeS003G005082F03LogK_exact : logRed q11EdgeS003G005082F03LogArgument = q11EdgeS003G005082F03LogK := by
  have hBridge1 : q11EdgeS003G005082F03LogArgument = N3.frac (88260857550288704097126432443160347774121) (2546832302238645700942492969128025000000) := rfl
  have hInt2 : (2546832302238645700942492969128025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-137702068660192900540205488927538367719 : Int) * 88260857550288704097126432443160347774121 + (4772085957805054689913055179558639865890 : Int) * 2546832302238645700942492969128025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G005082F03LogArgument.num = (88260857550288704097126432443160347774121 : Int) ∧ q11EdgeS003G005082F03LogArgument.den = (2546832302238645700942492969128025000000 : Nat) := N3.canonical hInt2 (-137702068660192900540205488927538367719) (4772085957805054689913055179558639865890) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 88260857550288704097126432443160347774121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (88260857550288704097126432443160347774121 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 88260857550288704097126432443160347774121 = 136 := N3.log2 hInt5 hInt6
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
  have hInt21 : (88260857550288704097126432443160347774121 : Int) * 1 * (162997267343273324860319550024193600000000 : Int) = (88260857550288704097126432443160347774121 : Int) * 2546832302238645700942492969128025000000 * (64 : Int) := rfl
  have hBridge22 : (q11EdgeS003G005082F03LogArgument / pow2z (6 : Int)) = N3.frac (88260857550288704097126432443160347774121) (162997267343273324860319550024193600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (88260857550288704097126432443160347774121 : Int) * 3 ≤ (4 : Int) * 162997267343273324860319550024193600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 387206496722227187149898902767293356677637 rfl
  have hBridge42 : (q11EdgeS003G005082F03LogArgument / pow2z (6 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (162997267343273324860319550024193600000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 162997267343273324860319550024193599999999 rfl
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : (88260857550288704097126432443160347774121 : Int) * 3 < (2 : Int) * 162997267343273324860319550024193600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 61211962035680537429259802718906156677636 rfl
  have hBridge46 : (q11EdgeS003G005082F03LogArgument / pow2z (6 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (136 : Int) - 130 = 6 := rfl
  have he : (Nat.log2 q11EdgeS003G005082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G005082F03LogArgument.den : Int) = 6 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 88260857550288704097126432443160347774121 : Int) - (Nat.log2 2546832302238645700942492969128025000000 : Int)) = 6
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS003G005082F03LogArgument 6 he hBridge42 hBridge46
theorem q11EdgeS003G005082F03LogDown_exact : rdn (q11EdgeS003G005082F03LogArgument / pow2z q11EdgeS003G005082F03LogK) = q11EdgeS003G005082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G005082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G005082F03LogK]
  have hBridge8 : pow2z q11EdgeS003G005082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082F03LogArgument = N3.frac (88260857550288704097126432443160347774121) (2546832302238645700942492969128025000000) := rfl
  have hInt10 : (2546832302238645700942492969128025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (81498633671636662430159775012096800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (88260857550288704097126432443160347774121 : Int) * 1 * (81498633671636662430159775012096800000000 : Int) = (88260857550288704097126432443160347774121 : Int) * 2546832302238645700942492969128025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G005082F03LogArgument / pow2z q11EdgeS003G005082F03LogK) = N3.frac (88260857550288704097126432443160347774121) (81498633671636662430159775012096800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (81498633671636662430159775012096800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1190741915318 : Int) * 81498633671636662430159775012096800000000 ≤ (88260857550288704097126432443160347774121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 58906706699621232990830327683256677584896 rfl
  have hInt18 : (88260857550288704097126432443160347774121 : Int) * 1099511627776 < ((1190741915318 : Int)+1) * 81498633671636662430159775012096800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22591926972015429439329447328840122415103 rfl
  have hBridge19 : (rdn (q11EdgeS003G005082F03LogArgument / pow2z q11EdgeS003G005082F03LogK)) = N3.frac (1190741915318) 1099511627776 := root129_rdn_cert (1190741915318 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G005082F03LogDown = N3.frac (595370957659) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1190741915318 : Int) * 549755813888 = (595370957659 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G005082F03LogArgument / pow2z q11EdgeS003G005082F03LogK)) = q11EdgeS003G005082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G005082F03LogUp_exact : rup (q11EdgeS003G005082F03LogArgument / pow2z q11EdgeS003G005082F03LogK) = q11EdgeS003G005082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G005082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G005082F03LogK]
  have hBridge8 : pow2z q11EdgeS003G005082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082F03LogArgument = N3.frac (88260857550288704097126432443160347774121) (2546832302238645700942492969128025000000) := rfl
  have hInt10 : (2546832302238645700942492969128025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (81498633671636662430159775012096800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (88260857550288704097126432443160347774121 : Int) * 1 * (81498633671636662430159775012096800000000 : Int) = (88260857550288704097126432443160347774121 : Int) * 2546832302238645700942492969128025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G005082F03LogArgument / pow2z q11EdgeS003G005082F03LogK) = N3.frac (88260857550288704097126432443160347774121) (81498633671636662430159775012096800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (81498633671636662430159775012096800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1190741915319 : Int)-1) * 81498633671636662430159775012096800000000 < (88260857550288704097126432443160347774121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 58906706699621232990830327683256677584895 rfl
  have hInt18 : (88260857550288704097126432443160347774121 : Int) * 1099511627776 ≤ (1190741915319 : Int) * 81498633671636662430159775012096800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22591926972015429439329447328840122415104 rfl
  have hBridge19 : (rup (q11EdgeS003G005082F03LogArgument / pow2z q11EdgeS003G005082F03LogK)) = N3.frac (1190741915319) 1099511627776 := root129_rup_cert (1190741915319 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G005082F03LogUp = N3.frac (1190741915319) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1190741915319 : Int) * 1099511627776 = (1190741915319 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G005082F03LogArgument / pow2z q11EdgeS003G005082F03LogK)) = q11EdgeS003G005082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G005082F03LogY_exact : logCoordinate q11EdgeS003G005082F03LogDown = q11EdgeS003G005082F03LogY := by
  have hBridge1 : q11EdgeS003G005082F03LogDown = N3.frac (595370957659) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((595370957659 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (45615143771 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G005082F03LogDown - (1 : Rat)) = N3.frac (45615143771) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((595370957659 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1145126771547 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G005082F03LogDown + (1 : Rat)) = N3.frac (1145126771547) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1145126771547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1145126771547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (45615143771 : Int) * 549755813888 * (1145126771547 : Int) = (45615143771 : Int) * 549755813888 * (1145126771547 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G005082F03LogDown - (1 : Rat)) / (q11EdgeS003G005082F03LogDown + (1 : Rat))) = N3.frac (45615143771) (1145126771547) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G005082F03LogDown = ((q11EdgeS003G005082F03LogDown - (1 : Rat)) / (q11EdgeS003G005082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G005082F03LogDown = N3.frac (45615143771) (1145126771547) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G005082F03LogY = N3.frac (45615143771) (1145126771547) := rfl
  have hInt23 : (1145126771547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1145126771547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (45615143771 : Int) * 1145126771547 = (45615143771 : Int) * 1145126771547 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G005082F03LogDown = q11EdgeS003G005082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G005082F03LogH0 : Rat := ((497857461002456871357282560399943744781770438953635645091295946336188787076416632779698309112147903374745256840926026865636 : Rat) / 497594022890769909833316005787007555627478337114629646411847576813081405344980682072571415360459304148969754031035992247955)
def q11EdgeS003G005082F03LogH1 : Rat := ((126607813505944161315608291371024950015497497079346393478048440901677918996453222626360571422835641 : Rat) / 379461761939263548744067363567506931079490332716208635611607493669997580869831729145440272696545995)
def q11EdgeS003G005082F03LogH2 : Rat := ((57940659802182417192371060527092731213820965490949268639203266020525647136 : Rat) / 289374916397777492177369205103869391330184445885693027265096634214853935555)
def q11EdgeS003G005082F03LogH3 : Rat := ((6312800281797190223276497006065473558633121837805 : Rat) / 44135062153442353005814176761388084755120141380479)
def q11EdgeS003G005082F03LogH4 : Rat := ((534933156448942496941084 : Rat) / 4808156184016735472168433)
def q11EdgeS003G005082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G005082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G005082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G005082F03LogP1 : Rat := ((2080741341249000100441 : Rat) / 1311315322913655128773209)
def q11EdgeS003G005082F03LogP2 : Rat := ((4329484529182687886863483112781628088394481 : Rat) / 1719547876108143623603149743950185120329356157681)
def q11EdgeS003G005082F03LogP3 : Rat := ((9008537446168381710321025015487460408346931657848753595430066121 : Rat) / 2254869478424240198784695104705475776598839838070335277390363383492368329)
def q11EdgeS003G005082F03LogP4 : Rat := ((18744436288432240600655679807688286733958653393241965588912229543576954603720271259361 : Rat) / 2956844898228027652551174261564989073346677917269158199570967483142838292492195292042391735297761)
def q11EdgeS003G005082F03LogP5 : Rat := ((39002323503748929613572497838301890291381157660783400357407442134057541331124950091825810838949654561478201 : Rat) / 3877356022525479816882981863275383550343987042451659582429981118024010950740109210955101937873708863498465615826254485049)
def q11EdgeS003G005082F03LogP6 : Rat := ((81153746919017948801325309466613667646295736792664946584361763725138758710229076870947332195834178335711649351757866858431986641 : Rat) / 5084436364729205035340503116537660634037651159796251619647992578940072127098206550836839084285658299867179419318950882784094088423420585402252241)
theorem q11EdgeS003G005082F03LogH6_exact : hsum (q11EdgeS003G005082F03LogY ^ 2) 6 0 = q11EdgeS003G005082F03LogH6 := by
  have hBridge1 : q11EdgeS003G005082F03LogY = N3.frac (45615143771) (1145126771547) := rfl
  have hInt2 : (1145126771547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1145126771547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1311315322913655128773209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (45615143771 : Int) * (45615143771 : Int) * (1311315322913655128773209 : Int) = (2080741341249000100441 : Int) * 1145126771547 * 1145126771547 := rfl
  have hBridge6 : (q11EdgeS003G005082F03LogY * q11EdgeS003G005082F03LogY) = N3.frac (2080741341249000100441) (1311315322913655128773209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082F03LogY ^ 2) = (q11EdgeS003G005082F03LogY * q11EdgeS003G005082F03LogY) := pow_two q11EdgeS003G005082F03LogY
  have hBridge8 : (q11EdgeS003G005082F03LogY ^ 2) = N3.frac (2080741341249000100441) (1311315322913655128773209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G005082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G005082F03LogH5_exact : hsum (q11EdgeS003G005082F03LogY ^ 2) 5 1 = q11EdgeS003G005082F03LogH5 := by
  have hBridge1 : q11EdgeS003G005082F03LogY = N3.frac (45615143771) (1145126771547) := rfl
  have hInt2 : (1145126771547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1145126771547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1311315322913655128773209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (45615143771 : Int) * (45615143771 : Int) * (1311315322913655128773209 : Int) = (2080741341249000100441 : Int) * 1145126771547 * 1145126771547 := rfl
  have hBridge6 : (q11EdgeS003G005082F03LogY * q11EdgeS003G005082F03LogY) = N3.frac (2080741341249000100441) (1311315322913655128773209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082F03LogY ^ 2) = (q11EdgeS003G005082F03LogY * q11EdgeS003G005082F03LogY) := pow_two q11EdgeS003G005082F03LogY
  have hBridge8 : (q11EdgeS003G005082F03LogY ^ 2) = N3.frac (2080741341249000100441) (1311315322913655128773209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G005082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1311315322913655128773209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2080741341249000100441 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1311315322913655128773209 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G005082F03LogY ^ 2) * q11EdgeS003G005082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G005082F03LogY ^ 2) * q11EdgeS003G005082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G005082F03LogY ^ 2) * q11EdgeS003G005082F03LogH6)) = q11EdgeS003G005082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G005082F03LogY ^ 2) 5 0 q11EdgeS003G005082F03LogH6 q11EdgeS003G005082F03LogH5 q11EdgeS003G005082F03LogH6_exact hBridge32
theorem q11EdgeS003G005082F03LogH4_exact : hsum (q11EdgeS003G005082F03LogY ^ 2) 4 2 = q11EdgeS003G005082F03LogH4 := by
  have hBridge1 : q11EdgeS003G005082F03LogY = N3.frac (45615143771) (1145126771547) := rfl
  have hInt2 : (1145126771547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1145126771547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1311315322913655128773209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (45615143771 : Int) * (45615143771 : Int) * (1311315322913655128773209 : Int) = (2080741341249000100441 : Int) * 1145126771547 * 1145126771547 := rfl
  have hBridge6 : (q11EdgeS003G005082F03LogY * q11EdgeS003G005082F03LogY) = N3.frac (2080741341249000100441) (1311315322913655128773209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082F03LogY ^ 2) = (q11EdgeS003G005082F03LogY * q11EdgeS003G005082F03LogY) := pow_two q11EdgeS003G005082F03LogY
  have hBridge8 : (q11EdgeS003G005082F03LogY ^ 2) = N3.frac (2080741341249000100441) (1311315322913655128773209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082F03LogH4 = N3.frac (534933156448942496941084) (4808156184016735472168433) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G005082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1311315322913655128773209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14424468552050206416505299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2080741341249000100441 : Int) * (1 : Int) * (14424468552050206416505299 : Int) = (2080741341249000100441 : Int) * 1311315322913655128773209 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G005082F03LogY ^ 2) * q11EdgeS003G005082F03LogH5) = N3.frac (2080741341249000100441) (14424468552050206416505299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14424468552050206416505299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4808156184016735472168433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14424468552050206416505299 + (2080741341249000100441 : Int) * 9) * (4808156184016735472168433 : Int) = (534933156448942496941084 : Int) * 9 * 14424468552050206416505299 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G005082F03LogY ^ 2) * q11EdgeS003G005082F03LogH5)) = N3.frac (534933156448942496941084) (4808156184016735472168433) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4808156184016735472168433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4808156184016735472168433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (534933156448942496941084 : Int) * 4808156184016735472168433 = (534933156448942496941084 : Int) * 4808156184016735472168433 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G005082F03LogY ^ 2) * q11EdgeS003G005082F03LogH5)) = q11EdgeS003G005082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G005082F03LogY ^ 2) 4 1 q11EdgeS003G005082F03LogH5 q11EdgeS003G005082F03LogH4 q11EdgeS003G005082F03LogH5_exact hBridge32
theorem q11EdgeS003G005082F03LogH3_exact : hsum (q11EdgeS003G005082F03LogY ^ 2) 3 3 = q11EdgeS003G005082F03LogH3 := by
  have hBridge1 : q11EdgeS003G005082F03LogY = N3.frac (45615143771) (1145126771547) := rfl
  have hInt2 : (1145126771547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1145126771547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1311315322913655128773209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (45615143771 : Int) * (45615143771 : Int) * (1311315322913655128773209 : Int) = (2080741341249000100441 : Int) * 1145126771547 * 1145126771547 := rfl
  have hBridge6 : (q11EdgeS003G005082F03LogY * q11EdgeS003G005082F03LogY) = N3.frac (2080741341249000100441) (1311315322913655128773209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082F03LogY ^ 2) = (q11EdgeS003G005082F03LogY * q11EdgeS003G005082F03LogY) := pow_two q11EdgeS003G005082F03LogY
  have hBridge8 : (q11EdgeS003G005082F03LogY ^ 2) = N3.frac (2080741341249000100441) (1311315322913655128773209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082F03LogH3 = N3.frac (6312800281797190223276497006065473558633121837805) (44135062153442353005814176761388084755120141380479) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G005082F03LogH4 = N3.frac (534933156448942496941084) (4808156184016735472168433) := rfl
  have hInt19 : (1311315322913655128773209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4808156184016735472168433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6305008879063193286544882394484012107874305911497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2080741341249000100441 : Int) * (534933156448942496941084 : Int) * (6305008879063193286544882394484012107874305911497 : Int) = (1113057533428133818802087368780207251259418044 : Int) * 1311315322913655128773209 * 4808156184016735472168433 := rfl
  have hBridge23 : ((q11EdgeS003G005082F03LogY ^ 2) * q11EdgeS003G005082F03LogH4) = N3.frac (1113057533428133818802087368780207251259418044) (6305008879063193286544882394484012107874305911497) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6305008879063193286544882394484012107874305911497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (44135062153442353005814176761388084755120141380479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6305008879063193286544882394484012107874305911497 + (1113057533428133818802087368780207251259418044 : Int) * 7) * (44135062153442353005814176761388084755120141380479 : Int) = (6312800281797190223276497006065473558633121837805 : Int) * 7 * 6305008879063193286544882394484012107874305911497 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G005082F03LogY ^ 2) * q11EdgeS003G005082F03LogH4)) = N3.frac (6312800281797190223276497006065473558633121837805) (44135062153442353005814176761388084755120141380479) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (44135062153442353005814176761388084755120141380479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (44135062153442353005814176761388084755120141380479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6312800281797190223276497006065473558633121837805 : Int) * 44135062153442353005814176761388084755120141380479 = (6312800281797190223276497006065473558633121837805 : Int) * 44135062153442353005814176761388084755120141380479 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G005082F03LogY ^ 2) * q11EdgeS003G005082F03LogH4)) = q11EdgeS003G005082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G005082F03LogY ^ 2) 3 2 q11EdgeS003G005082F03LogH4 q11EdgeS003G005082F03LogH3 q11EdgeS003G005082F03LogH4_exact hBridge32
theorem q11EdgeS003G005082F03LogH2_exact : hsum (q11EdgeS003G005082F03LogY ^ 2) 2 4 = q11EdgeS003G005082F03LogH2 := by
  have hBridge1 : q11EdgeS003G005082F03LogY = N3.frac (45615143771) (1145126771547) := rfl
  have hInt2 : (1145126771547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1145126771547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1311315322913655128773209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (45615143771 : Int) * (45615143771 : Int) * (1311315322913655128773209 : Int) = (2080741341249000100441 : Int) * 1145126771547 * 1145126771547 := rfl
  have hBridge6 : (q11EdgeS003G005082F03LogY * q11EdgeS003G005082F03LogY) = N3.frac (2080741341249000100441) (1311315322913655128773209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082F03LogY ^ 2) = (q11EdgeS003G005082F03LogY * q11EdgeS003G005082F03LogY) := pow_two q11EdgeS003G005082F03LogY
  have hBridge8 : (q11EdgeS003G005082F03LogY ^ 2) = N3.frac (2080741341249000100441) (1311315322913655128773209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082F03LogH2 = N3.frac (57940659802182417192371060527092731213820965490949268639203266020525647136) (289374916397777492177369205103869391330184445885693027265096634214853935555) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G005082F03LogH3 = N3.frac (6312800281797190223276497006065473558633121837805) (44135062153442353005814176761388084755120141380479) := rfl
  have hInt19 : (1311315322913655128773209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (44135062153442353005814176761388084755120141380479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57874983279555498435473841020773878266036889177138605453019326842970787111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2080741341249000100441 : Int) * (6312800281797190223276497006065473558633121837805 : Int) * (57874983279555498435473841020773878266036889177138605453019326842970787111 : Int) = (13135304525383751379443901263770589556815262762132637236787835510972005 : Int) * 1311315322913655128773209 * 44135062153442353005814176761388084755120141380479 := rfl
  have hBridge23 : ((q11EdgeS003G005082F03LogY ^ 2) * q11EdgeS003G005082F03LogH3) = N3.frac (13135304525383751379443901263770589556815262762132637236787835510972005) (57874983279555498435473841020773878266036889177138605453019326842970787111) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (57874983279555498435473841020773878266036889177138605453019326842970787111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (289374916397777492177369205103869391330184445885693027265096634214853935555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 57874983279555498435473841020773878266036889177138605453019326842970787111 + (13135304525383751379443901263770589556815262762132637236787835510972005 : Int) * 5) * (289374916397777492177369205103869391330184445885693027265096634214853935555 : Int) = (57940659802182417192371060527092731213820965490949268639203266020525647136 : Int) * 5 * 57874983279555498435473841020773878266036889177138605453019326842970787111 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G005082F03LogY ^ 2) * q11EdgeS003G005082F03LogH3)) = N3.frac (57940659802182417192371060527092731213820965490949268639203266020525647136) (289374916397777492177369205103869391330184445885693027265096634214853935555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (289374916397777492177369205103869391330184445885693027265096634214853935555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (289374916397777492177369205103869391330184445885693027265096634214853935555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (57940659802182417192371060527092731213820965490949268639203266020525647136 : Int) * 289374916397777492177369205103869391330184445885693027265096634214853935555 = (57940659802182417192371060527092731213820965490949268639203266020525647136 : Int) * 289374916397777492177369205103869391330184445885693027265096634214853935555 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G005082F03LogY ^ 2) * q11EdgeS003G005082F03LogH3)) = q11EdgeS003G005082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G005082F03LogY ^ 2) 2 3 q11EdgeS003G005082F03LogH3 q11EdgeS003G005082F03LogH2 q11EdgeS003G005082F03LogH3_exact hBridge32
theorem q11EdgeS003G005082F03LogH1_exact : hsum (q11EdgeS003G005082F03LogY ^ 2) 1 5 = q11EdgeS003G005082F03LogH1 := by
  have hBridge1 : q11EdgeS003G005082F03LogY = N3.frac (45615143771) (1145126771547) := rfl
  have hInt2 : (1145126771547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1145126771547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1311315322913655128773209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (45615143771 : Int) * (45615143771 : Int) * (1311315322913655128773209 : Int) = (2080741341249000100441 : Int) * 1145126771547 * 1145126771547 := rfl
  have hBridge6 : (q11EdgeS003G005082F03LogY * q11EdgeS003G005082F03LogY) = N3.frac (2080741341249000100441) (1311315322913655128773209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082F03LogY ^ 2) = (q11EdgeS003G005082F03LogY * q11EdgeS003G005082F03LogY) := pow_two q11EdgeS003G005082F03LogY
  have hBridge8 : (q11EdgeS003G005082F03LogY ^ 2) = N3.frac (2080741341249000100441) (1311315322913655128773209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082F03LogH1 = N3.frac (126607813505944161315608291371024950015497497079346393478048440901677918996453222626360571422835641) (379461761939263548744067363567506931079490332716208635611607493669997580869831729145440272696545995) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G005082F03LogH2 = N3.frac (57940659802182417192371060527092731213820965490949268639203266020525647136) (289374916397777492177369205103869391330184445885693027265096634214853935555) := rfl
  have hInt19 : (1311315322913655128773209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (289374916397777492177369205103869391330184445885693027265096634214853935555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (379461761939263548744067363567506931079490332716208635611607493669997580869831729145440272696545995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2080741341249000100441 : Int) * (57940659802182417192371060527092731213820965490949268639203266020525647136 : Int) * (379461761939263548744067363567506931079490332716208635611607493669997580869831729145440272696545995 : Int) = (120559526189645067585836848522639655667386173943514940845943011678725373175979577880480523986976 : Int) * 1311315322913655128773209 * 289374916397777492177369205103869391330184445885693027265096634214853935555 := rfl
  have hBridge23 : ((q11EdgeS003G005082F03LogY ^ 2) * q11EdgeS003G005082F03LogH2) = N3.frac (120559526189645067585836848522639655667386173943514940845943011678725373175979577880480523986976) (379461761939263548744067363567506931079490332716208635611607493669997580869831729145440272696545995) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (379461761939263548744067363567506931079490332716208635611607493669997580869831729145440272696545995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (379461761939263548744067363567506931079490332716208635611607493669997580869831729145440272696545995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 379461761939263548744067363567506931079490332716208635611607493669997580869831729145440272696545995 + (120559526189645067585836848522639655667386173943514940845943011678725373175979577880480523986976 : Int) * 3) * (379461761939263548744067363567506931079490332716208635611607493669997580869831729145440272696545995 : Int) = (126607813505944161315608291371024950015497497079346393478048440901677918996453222626360571422835641 : Int) * 3 * 379461761939263548744067363567506931079490332716208635611607493669997580869831729145440272696545995 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G005082F03LogY ^ 2) * q11EdgeS003G005082F03LogH2)) = N3.frac (126607813505944161315608291371024950015497497079346393478048440901677918996453222626360571422835641) (379461761939263548744067363567506931079490332716208635611607493669997580869831729145440272696545995) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (379461761939263548744067363567506931079490332716208635611607493669997580869831729145440272696545995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (379461761939263548744067363567506931079490332716208635611607493669997580869831729145440272696545995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (126607813505944161315608291371024950015497497079346393478048440901677918996453222626360571422835641 : Int) * 379461761939263548744067363567506931079490332716208635611607493669997580869831729145440272696545995 = (126607813505944161315608291371024950015497497079346393478048440901677918996453222626360571422835641 : Int) * 379461761939263548744067363567506931079490332716208635611607493669997580869831729145440272696545995 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G005082F03LogY ^ 2) * q11EdgeS003G005082F03LogH2)) = q11EdgeS003G005082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G005082F03LogY ^ 2) 1 4 q11EdgeS003G005082F03LogH2 q11EdgeS003G005082F03LogH1 q11EdgeS003G005082F03LogH2_exact hBridge32
theorem q11EdgeS003G005082F03LogH0_exact : hsum (q11EdgeS003G005082F03LogY ^ 2) 0 6 = q11EdgeS003G005082F03LogH0 := by
  have hBridge1 : q11EdgeS003G005082F03LogY = N3.frac (45615143771) (1145126771547) := rfl
  have hInt2 : (1145126771547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1145126771547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1311315322913655128773209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (45615143771 : Int) * (45615143771 : Int) * (1311315322913655128773209 : Int) = (2080741341249000100441 : Int) * 1145126771547 * 1145126771547 := rfl
  have hBridge6 : (q11EdgeS003G005082F03LogY * q11EdgeS003G005082F03LogY) = N3.frac (2080741341249000100441) (1311315322913655128773209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082F03LogY ^ 2) = (q11EdgeS003G005082F03LogY * q11EdgeS003G005082F03LogY) := pow_two q11EdgeS003G005082F03LogY
  have hBridge8 : (q11EdgeS003G005082F03LogY ^ 2) = N3.frac (2080741341249000100441) (1311315322913655128773209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082F03LogH0 = N3.frac (497857461002456871357282560399943744781770438953635645091295946336188787076416632779698309112147903374745256840926026865636) (497594022890769909833316005787007555627478337114629646411847576813081405344980682072571415360459304148969754031035992247955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G005082F03LogH1 = N3.frac (126607813505944161315608291371024950015497497079346393478048440901677918996453222626360571422835641) (379461761939263548744067363567506931079490332716208635611607493669997580869831729145440272696545995) := rfl
  have hInt19 : (1311315322913655128773209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (379461761939263548744067363567506931079490332716208635611607493669997580869831729145440272696545995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (497594022890769909833316005787007555627478337114629646411847576813081405344980682072571415360459304148969754031035992247955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2080741341249000100441 : Int) * (126607813505944161315608291371024950015497497079346393478048440901677918996453222626360571422835641 : Int) * (497594022890769909833316005787007555627478337114629646411847576813081405344980682072571415360459304148969754031035992247955 : Int) = (263438111686961523966554612936189154292101839005998679448369523107381731435950707126893751688599225775502809890034617681 : Int) * 1311315322913655128773209 * 379461761939263548744067363567506931079490332716208635611607493669997580869831729145440272696545995 := rfl
  have hBridge23 : ((q11EdgeS003G005082F03LogY ^ 2) * q11EdgeS003G005082F03LogH1) = N3.frac (263438111686961523966554612936189154292101839005998679448369523107381731435950707126893751688599225775502809890034617681) (497594022890769909833316005787007555627478337114629646411847576813081405344980682072571415360459304148969754031035992247955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (497594022890769909833316005787007555627478337114629646411847576813081405344980682072571415360459304148969754031035992247955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (497594022890769909833316005787007555627478337114629646411847576813081405344980682072571415360459304148969754031035992247955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 497594022890769909833316005787007555627478337114629646411847576813081405344980682072571415360459304148969754031035992247955 + (263438111686961523966554612936189154292101839005998679448369523107381731435950707126893751688599225775502809890034617681 : Int) * 1) * (497594022890769909833316005787007555627478337114629646411847576813081405344980682072571415360459304148969754031035992247955 : Int) = (497857461002456871357282560399943744781770438953635645091295946336188787076416632779698309112147903374745256840926026865636 : Int) * 1 * 497594022890769909833316005787007555627478337114629646411847576813081405344980682072571415360459304148969754031035992247955 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G005082F03LogY ^ 2) * q11EdgeS003G005082F03LogH1)) = N3.frac (497857461002456871357282560399943744781770438953635645091295946336188787076416632779698309112147903374745256840926026865636) (497594022890769909833316005787007555627478337114629646411847576813081405344980682072571415360459304148969754031035992247955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (497594022890769909833316005787007555627478337114629646411847576813081405344980682072571415360459304148969754031035992247955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (497594022890769909833316005787007555627478337114629646411847576813081405344980682072571415360459304148969754031035992247955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (497857461002456871357282560399943744781770438953635645091295946336188787076416632779698309112147903374745256840926026865636 : Int) * 497594022890769909833316005787007555627478337114629646411847576813081405344980682072571415360459304148969754031035992247955 = (497857461002456871357282560399943744781770438953635645091295946336188787076416632779698309112147903374745256840926026865636 : Int) * 497594022890769909833316005787007555627478337114629646411847576813081405344980682072571415360459304148969754031035992247955 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G005082F03LogY ^ 2) * q11EdgeS003G005082F03LogH1)) = q11EdgeS003G005082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G005082F03LogY ^ 2) 0 5 q11EdgeS003G005082F03LogH1 q11EdgeS003G005082F03LogH0 q11EdgeS003G005082F03LogH1_exact hBridge32
theorem q11EdgeS003G005082F03LogP0_exact : (q11EdgeS003G005082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G005082F03LogP0 := by
  have hBridge1 : q11EdgeS003G005082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G005082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G005082F03LogP1_exact : (q11EdgeS003G005082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G005082F03LogP1 := by
  have hBridge1 : q11EdgeS003G005082F03LogP1 = N3.frac (2080741341249000100441) (1311315322913655128773209) := rfl
  have hBridge2 : q11EdgeS003G005082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G005082F03LogY = N3.frac (45615143771) (1145126771547) := rfl
  have hInt4 : (1145126771547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1145126771547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1311315322913655128773209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (45615143771 : Int) * (45615143771 : Int) * (1311315322913655128773209 : Int) = (2080741341249000100441 : Int) * 1145126771547 * 1145126771547 := rfl
  have hBridge8 : (q11EdgeS003G005082F03LogY * q11EdgeS003G005082F03LogY) = N3.frac (2080741341249000100441) (1311315322913655128773209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082F03LogY ^ 2) = (q11EdgeS003G005082F03LogY * q11EdgeS003G005082F03LogY) := pow_two q11EdgeS003G005082F03LogY
  have hBridge10 : (q11EdgeS003G005082F03LogY ^ 2) = N3.frac (2080741341249000100441) (1311315322913655128773209) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1311315322913655128773209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1311315322913655128773209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2080741341249000100441 : Int) * (1311315322913655128773209 : Int) = (2080741341249000100441 : Int) * 1 * 1311315322913655128773209 := rfl
  have hBridge15 : (q11EdgeS003G005082F03LogP0 * (q11EdgeS003G005082F03LogY ^ 2)) = N3.frac (2080741341249000100441) (1311315322913655128773209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1311315322913655128773209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1311315322913655128773209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2080741341249000100441 : Int) * 1311315322913655128773209 = (2080741341249000100441 : Int) * 1311315322913655128773209 := rfl
  have hBridge19 : (q11EdgeS003G005082F03LogP0 * (q11EdgeS003G005082F03LogY ^ 2)) = q11EdgeS003G005082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082F03LogY ^ 2) 0 q11EdgeS003G005082F03LogP0 q11EdgeS003G005082F03LogP1 q11EdgeS003G005082F03LogP0_exact hBridge19
theorem q11EdgeS003G005082F03LogP2_exact : (q11EdgeS003G005082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G005082F03LogP2 := by
  have hBridge1 : q11EdgeS003G005082F03LogP2 = N3.frac (4329484529182687886863483112781628088394481) (1719547876108143623603149743950185120329356157681) := rfl
  have hBridge2 : q11EdgeS003G005082F03LogP1 = N3.frac (2080741341249000100441) (1311315322913655128773209) := rfl
  have hBridge3 : q11EdgeS003G005082F03LogY = N3.frac (45615143771) (1145126771547) := rfl
  have hInt4 : (1145126771547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1145126771547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1311315322913655128773209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (45615143771 : Int) * (45615143771 : Int) * (1311315322913655128773209 : Int) = (2080741341249000100441 : Int) * 1145126771547 * 1145126771547 := rfl
  have hBridge8 : (q11EdgeS003G005082F03LogY * q11EdgeS003G005082F03LogY) = N3.frac (2080741341249000100441) (1311315322913655128773209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082F03LogY ^ 2) = (q11EdgeS003G005082F03LogY * q11EdgeS003G005082F03LogY) := pow_two q11EdgeS003G005082F03LogY
  have hBridge10 : (q11EdgeS003G005082F03LogY ^ 2) = N3.frac (2080741341249000100441) (1311315322913655128773209) := hBridge9.trans hBridge8
  have hInt11 : (1311315322913655128773209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1311315322913655128773209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1719547876108143623603149743950185120329356157681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2080741341249000100441 : Int) * (2080741341249000100441 : Int) * (1719547876108143623603149743950185120329356157681 : Int) = (4329484529182687886863483112781628088394481 : Int) * 1311315322913655128773209 * 1311315322913655128773209 := rfl
  have hBridge15 : (q11EdgeS003G005082F03LogP1 * (q11EdgeS003G005082F03LogY ^ 2)) = N3.frac (4329484529182687886863483112781628088394481) (1719547876108143623603149743950185120329356157681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1719547876108143623603149743950185120329356157681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1719547876108143623603149743950185120329356157681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4329484529182687886863483112781628088394481 : Int) * 1719547876108143623603149743950185120329356157681 = (4329484529182687886863483112781628088394481 : Int) * 1719547876108143623603149743950185120329356157681 := rfl
  have hBridge19 : (q11EdgeS003G005082F03LogP1 * (q11EdgeS003G005082F03LogY ^ 2)) = q11EdgeS003G005082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082F03LogY ^ 2) 1 q11EdgeS003G005082F03LogP1 q11EdgeS003G005082F03LogP2 q11EdgeS003G005082F03LogP1_exact hBridge19
theorem q11EdgeS003G005082F03LogP3_exact : (q11EdgeS003G005082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G005082F03LogP3 := by
  have hBridge1 : q11EdgeS003G005082F03LogP3 = N3.frac (9008537446168381710321025015487460408346931657848753595430066121) (2254869478424240198784695104705475776598839838070335277390363383492368329) := rfl
  have hBridge2 : q11EdgeS003G005082F03LogP2 = N3.frac (4329484529182687886863483112781628088394481) (1719547876108143623603149743950185120329356157681) := rfl
  have hBridge3 : q11EdgeS003G005082F03LogY = N3.frac (45615143771) (1145126771547) := rfl
  have hInt4 : (1145126771547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1145126771547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1311315322913655128773209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (45615143771 : Int) * (45615143771 : Int) * (1311315322913655128773209 : Int) = (2080741341249000100441 : Int) * 1145126771547 * 1145126771547 := rfl
  have hBridge8 : (q11EdgeS003G005082F03LogY * q11EdgeS003G005082F03LogY) = N3.frac (2080741341249000100441) (1311315322913655128773209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082F03LogY ^ 2) = (q11EdgeS003G005082F03LogY * q11EdgeS003G005082F03LogY) := pow_two q11EdgeS003G005082F03LogY
  have hBridge10 : (q11EdgeS003G005082F03LogY ^ 2) = N3.frac (2080741341249000100441) (1311315322913655128773209) := hBridge9.trans hBridge8
  have hInt11 : (1719547876108143623603149743950185120329356157681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1311315322913655128773209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2254869478424240198784695104705475776598839838070335277390363383492368329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4329484529182687886863483112781628088394481 : Int) * (2080741341249000100441 : Int) * (2254869478424240198784695104705475776598839838070335277390363383492368329 : Int) = (9008537446168381710321025015487460408346931657848753595430066121 : Int) * 1719547876108143623603149743950185120329356157681 * 1311315322913655128773209 := rfl
  have hBridge15 : (q11EdgeS003G005082F03LogP2 * (q11EdgeS003G005082F03LogY ^ 2)) = N3.frac (9008537446168381710321025015487460408346931657848753595430066121) (2254869478424240198784695104705475776598839838070335277390363383492368329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2254869478424240198784695104705475776598839838070335277390363383492368329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2254869478424240198784695104705475776598839838070335277390363383492368329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9008537446168381710321025015487460408346931657848753595430066121 : Int) * 2254869478424240198784695104705475776598839838070335277390363383492368329 = (9008537446168381710321025015487460408346931657848753595430066121 : Int) * 2254869478424240198784695104705475776598839838070335277390363383492368329 := rfl
  have hBridge19 : (q11EdgeS003G005082F03LogP2 * (q11EdgeS003G005082F03LogY ^ 2)) = q11EdgeS003G005082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082F03LogY ^ 2) 2 q11EdgeS003G005082F03LogP2 q11EdgeS003G005082F03LogP3 q11EdgeS003G005082F03LogP2_exact hBridge19
theorem q11EdgeS003G005082F03LogP4_exact : (q11EdgeS003G005082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G005082F03LogP4 := by
  have hBridge1 : q11EdgeS003G005082F03LogP4 = N3.frac (18744436288432240600655679807688286733958653393241965588912229543576954603720271259361) (2956844898228027652551174261564989073346677917269158199570967483142838292492195292042391735297761) := rfl
  have hBridge2 : q11EdgeS003G005082F03LogP3 = N3.frac (9008537446168381710321025015487460408346931657848753595430066121) (2254869478424240198784695104705475776598839838070335277390363383492368329) := rfl
  have hBridge3 : q11EdgeS003G005082F03LogY = N3.frac (45615143771) (1145126771547) := rfl
  have hInt4 : (1145126771547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1145126771547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1311315322913655128773209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (45615143771 : Int) * (45615143771 : Int) * (1311315322913655128773209 : Int) = (2080741341249000100441 : Int) * 1145126771547 * 1145126771547 := rfl
  have hBridge8 : (q11EdgeS003G005082F03LogY * q11EdgeS003G005082F03LogY) = N3.frac (2080741341249000100441) (1311315322913655128773209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082F03LogY ^ 2) = (q11EdgeS003G005082F03LogY * q11EdgeS003G005082F03LogY) := pow_two q11EdgeS003G005082F03LogY
  have hBridge10 : (q11EdgeS003G005082F03LogY ^ 2) = N3.frac (2080741341249000100441) (1311315322913655128773209) := hBridge9.trans hBridge8
  have hInt11 : (2254869478424240198784695104705475776598839838070335277390363383492368329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1311315322913655128773209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2956844898228027652551174261564989073346677917269158199570967483142838292492195292042391735297761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9008537446168381710321025015487460408346931657848753595430066121 : Int) * (2080741341249000100441 : Int) * (2956844898228027652551174261564989073346677917269158199570967483142838292492195292042391735297761 : Int) = (18744436288432240600655679807688286733958653393241965588912229543576954603720271259361 : Int) * 2254869478424240198784695104705475776598839838070335277390363383492368329 * 1311315322913655128773209 := rfl
  have hBridge15 : (q11EdgeS003G005082F03LogP3 * (q11EdgeS003G005082F03LogY ^ 2)) = N3.frac (18744436288432240600655679807688286733958653393241965588912229543576954603720271259361) (2956844898228027652551174261564989073346677917269158199570967483142838292492195292042391735297761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2956844898228027652551174261564989073346677917269158199570967483142838292492195292042391735297761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2956844898228027652551174261564989073346677917269158199570967483142838292492195292042391735297761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18744436288432240600655679807688286733958653393241965588912229543576954603720271259361 : Int) * 2956844898228027652551174261564989073346677917269158199570967483142838292492195292042391735297761 = (18744436288432240600655679807688286733958653393241965588912229543576954603720271259361 : Int) * 2956844898228027652551174261564989073346677917269158199570967483142838292492195292042391735297761 := rfl
  have hBridge19 : (q11EdgeS003G005082F03LogP3 * (q11EdgeS003G005082F03LogY ^ 2)) = q11EdgeS003G005082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082F03LogY ^ 2) 3 q11EdgeS003G005082F03LogP3 q11EdgeS003G005082F03LogP4 q11EdgeS003G005082F03LogP3_exact hBridge19
theorem q11EdgeS003G005082F03LogP5_exact : (q11EdgeS003G005082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G005082F03LogP5 := by
  have hBridge1 : q11EdgeS003G005082F03LogP5 = N3.frac (39002323503748929613572497838301890291381157660783400357407442134057541331124950091825810838949654561478201) (3877356022525479816882981863275383550343987042451659582429981118024010950740109210955101937873708863498465615826254485049) := rfl
  have hBridge2 : q11EdgeS003G005082F03LogP4 = N3.frac (18744436288432240600655679807688286733958653393241965588912229543576954603720271259361) (2956844898228027652551174261564989073346677917269158199570967483142838292492195292042391735297761) := rfl
  have hBridge3 : q11EdgeS003G005082F03LogY = N3.frac (45615143771) (1145126771547) := rfl
  have hInt4 : (1145126771547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1145126771547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1311315322913655128773209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (45615143771 : Int) * (45615143771 : Int) * (1311315322913655128773209 : Int) = (2080741341249000100441 : Int) * 1145126771547 * 1145126771547 := rfl
  have hBridge8 : (q11EdgeS003G005082F03LogY * q11EdgeS003G005082F03LogY) = N3.frac (2080741341249000100441) (1311315322913655128773209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082F03LogY ^ 2) = (q11EdgeS003G005082F03LogY * q11EdgeS003G005082F03LogY) := pow_two q11EdgeS003G005082F03LogY
  have hBridge10 : (q11EdgeS003G005082F03LogY ^ 2) = N3.frac (2080741341249000100441) (1311315322913655128773209) := hBridge9.trans hBridge8
  have hInt11 : (2956844898228027652551174261564989073346677917269158199570967483142838292492195292042391735297761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1311315322913655128773209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3877356022525479816882981863275383550343987042451659582429981118024010950740109210955101937873708863498465615826254485049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18744436288432240600655679807688286733958653393241965588912229543576954603720271259361 : Int) * (2080741341249000100441 : Int) * (3877356022525479816882981863275383550343987042451659582429981118024010950740109210955101937873708863498465615826254485049 : Int) = (39002323503748929613572497838301890291381157660783400357407442134057541331124950091825810838949654561478201 : Int) * 2956844898228027652551174261564989073346677917269158199570967483142838292492195292042391735297761 * 1311315322913655128773209 := rfl
  have hBridge15 : (q11EdgeS003G005082F03LogP4 * (q11EdgeS003G005082F03LogY ^ 2)) = N3.frac (39002323503748929613572497838301890291381157660783400357407442134057541331124950091825810838949654561478201) (3877356022525479816882981863275383550343987042451659582429981118024010950740109210955101937873708863498465615826254485049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3877356022525479816882981863275383550343987042451659582429981118024010950740109210955101937873708863498465615826254485049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3877356022525479816882981863275383550343987042451659582429981118024010950740109210955101937873708863498465615826254485049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (39002323503748929613572497838301890291381157660783400357407442134057541331124950091825810838949654561478201 : Int) * 3877356022525479816882981863275383550343987042451659582429981118024010950740109210955101937873708863498465615826254485049 = (39002323503748929613572497838301890291381157660783400357407442134057541331124950091825810838949654561478201 : Int) * 3877356022525479816882981863275383550343987042451659582429981118024010950740109210955101937873708863498465615826254485049 := rfl
  have hBridge19 : (q11EdgeS003G005082F03LogP4 * (q11EdgeS003G005082F03LogY ^ 2)) = q11EdgeS003G005082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082F03LogY ^ 2) 4 q11EdgeS003G005082F03LogP4 q11EdgeS003G005082F03LogP5 q11EdgeS003G005082F03LogP4_exact hBridge19
theorem q11EdgeS003G005082F03LogP6_exact : (q11EdgeS003G005082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G005082F03LogP6 := by
  have hBridge1 : q11EdgeS003G005082F03LogP6 = N3.frac (81153746919017948801325309466613667646295736792664946584361763725138758710229076870947332195834178335711649351757866858431986641) (5084436364729205035340503116537660634037651159796251619647992578940072127098206550836839084285658299867179419318950882784094088423420585402252241) := rfl
  have hBridge2 : q11EdgeS003G005082F03LogP5 = N3.frac (39002323503748929613572497838301890291381157660783400357407442134057541331124950091825810838949654561478201) (3877356022525479816882981863275383550343987042451659582429981118024010950740109210955101937873708863498465615826254485049) := rfl
  have hBridge3 : q11EdgeS003G005082F03LogY = N3.frac (45615143771) (1145126771547) := rfl
  have hInt4 : (1145126771547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1145126771547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1311315322913655128773209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (45615143771 : Int) * (45615143771 : Int) * (1311315322913655128773209 : Int) = (2080741341249000100441 : Int) * 1145126771547 * 1145126771547 := rfl
  have hBridge8 : (q11EdgeS003G005082F03LogY * q11EdgeS003G005082F03LogY) = N3.frac (2080741341249000100441) (1311315322913655128773209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082F03LogY ^ 2) = (q11EdgeS003G005082F03LogY * q11EdgeS003G005082F03LogY) := pow_two q11EdgeS003G005082F03LogY
  have hBridge10 : (q11EdgeS003G005082F03LogY ^ 2) = N3.frac (2080741341249000100441) (1311315322913655128773209) := hBridge9.trans hBridge8
  have hInt11 : (3877356022525479816882981863275383550343987042451659582429981118024010950740109210955101937873708863498465615826254485049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1311315322913655128773209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5084436364729205035340503116537660634037651159796251619647992578940072127098206550836839084285658299867179419318950882784094088423420585402252241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (39002323503748929613572497838301890291381157660783400357407442134057541331124950091825810838949654561478201 : Int) * (2080741341249000100441 : Int) * (5084436364729205035340503116537660634037651159796251619647992578940072127098206550836839084285658299867179419318950882784094088423420585402252241 : Int) = (81153746919017948801325309466613667646295736792664946584361763725138758710229076870947332195834178335711649351757866858431986641 : Int) * 3877356022525479816882981863275383550343987042451659582429981118024010950740109210955101937873708863498465615826254485049 * 1311315322913655128773209 := rfl
  have hBridge15 : (q11EdgeS003G005082F03LogP5 * (q11EdgeS003G005082F03LogY ^ 2)) = N3.frac (81153746919017948801325309466613667646295736792664946584361763725138758710229076870947332195834178335711649351757866858431986641) (5084436364729205035340503116537660634037651159796251619647992578940072127098206550836839084285658299867179419318950882784094088423420585402252241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5084436364729205035340503116537660634037651159796251619647992578940072127098206550836839084285658299867179419318950882784094088423420585402252241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5084436364729205035340503116537660634037651159796251619647992578940072127098206550836839084285658299867179419318950882784094088423420585402252241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (81153746919017948801325309466613667646295736792664946584361763725138758710229076870947332195834178335711649351757866858431986641 : Int) * 5084436364729205035340503116537660634037651159796251619647992578940072127098206550836839084285658299867179419318950882784094088423420585402252241 = (81153746919017948801325309466613667646295736792664946584361763725138758710229076870947332195834178335711649351757866858431986641 : Int) * 5084436364729205035340503116537660634037651159796251619647992578940072127098206550836839084285658299867179419318950882784094088423420585402252241 := rfl
  have hBridge19 : (q11EdgeS003G005082F03LogP5 * (q11EdgeS003G005082F03LogY ^ 2)) = q11EdgeS003G005082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082F03LogY ^ 2) 5 q11EdgeS003G005082F03LogP5 q11EdgeS003G005082F03LogP6 q11EdgeS003G005082F03LogP5_exact hBridge19
def q11EdgeS003G005082F03LogPositive : QI := ⟨((1949129753325 : Rat) / 549755813888), ((974564876663 : Rat) / 274877906944)⟩
theorem q11EdgeS003G005082F03LogPositive_exact : logPos q11EdgeS003G005082F03LogArgument q11EdgeS003G005082F03LogK = q11EdgeS003G005082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G005082F03LogArgument q11EdgeS003G005082F03LogK q11EdgeS003G005082F03LogDown q11EdgeS003G005082F03LogUp q11EdgeS003G005082F03LogY q11EdgeS003G005082F03LogH0 q11EdgeS003G005082F03LogP6 q11EdgeS003G005082F03LogPositive
    q11EdgeS003G005082F03LogDown_exact q11EdgeS003G005082F03LogUp_exact q11EdgeS003G005082F03LogY_exact q11EdgeS003G005082F03LogH0_exact q11EdgeS003G005082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G005082F03LogDown = N3.frac (595370957659) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G005082F03LogUp = N3.frac (1190741915319) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G005082F03LogY = N3.frac (45615143771) (1145126771547) := rfl
  have hBridge7 : q11EdgeS003G005082F03LogH0 = N3.frac (497857461002456871357282560399943744781770438953635645091295946336188787076416632779698309112147903374745256840926026865636) (497594022890769909833316005787007555627478337114629646411847576813081405344980682072571415360459304148969754031035992247955) := rfl
  have hBridge8 : q11EdgeS003G005082F03LogP6 = N3.frac (81153746919017948801325309466613667646295736792664946584361763725138758710229076870947332195834178335711649351757866858431986641) (5084436364729205035340503116537660634037651159796251619647992578940072127098206550836839084285658299867179419318950882784094088423420585402252241) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (595370957659 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 595370957658 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G005082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1145126771547 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1145126771546 rfl
  have hInt15 : (0 : Int) * 1145126771547 ≤ (45615143771 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45615143771 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G005082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1145126771547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (497594022890769909833316005787007555627478337114629646411847576813081405344980682072571415360459304148969754031035992247955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (569808236973991363072637446608317131093790279980755954258173168367419004779595398242845725632319128239187876779710935042658428262936385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (45615143771 : Int) * (497857461002456871357282560399943744781770438953635645091295946336188787076416632779698309112147903374745256840926026865636 : Int) * (569808236973991363072637446608317131093790279980755954258173168367419004779595398242845725632319128239187876779710935042658428262936385 : Int) = (22709839661092095971189295900514425178532589592787868753989795012834752222688851467741649740156225975055220981299161992251794639353356 : Int) * 1145126771547 * 497594022890769909833316005787007555627478337114629646411847576813081405344980682072571415360459304148969754031035992247955 := rfl
  have hBridge21 : (q11EdgeS003G005082F03LogY * q11EdgeS003G005082F03LogH0) = N3.frac (22709839661092095971189295900514425178532589592787868753989795012834752222688851467741649740156225975055220981299161992251794639353356) (569808236973991363072637446608317131093790279980755954258173168367419004779595398242845725632319128239187876779710935042658428262936385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (569808236973991363072637446608317131093790279980755954258173168367419004779595398242845725632319128239187876779710935042658428262936385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (569808236973991363072637446608317131093790279980755954258173168367419004779595398242845725632319128239187876779710935042658428262936385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (22709839661092095971189295900514425178532589592787868753989795012834752222688851467741649740156225975055220981299161992251794639353356 : Int) * (569808236973991363072637446608317131093790279980755954258173168367419004779595398242845725632319128239187876779710935042658428262936385 : Int) = (45419679322184191942378591801028850357065179185575737507979590025669504445377702935483299480312451950110441962598323984503589278706712 : Int) * 1 * 569808236973991363072637446608317131093790279980755954258173168367419004779595398242845725632319128239187876779710935042658428262936385 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G005082F03LogY * q11EdgeS003G005082F03LogH0)) = N3.frac (45419679322184191942378591801028850357065179185575737507979590025669504445377702935483299480312451950110441962598323984503589278706712) (569808236973991363072637446608317131093790279980755954258173168367419004779595398242845725632319128239187876779710935042658428262936385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1145126771547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (5084436364729205035340503116537660634037651159796251619647992578940072127098206550836839084285658299867179419318950882784094088423420585402252241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (5822324199478519543023286373687463226495448531860481819519575534501059338091290320973555871742383709640507987349712385877615286519399562104221905078875786827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (45615143771 : Int) * (81153746919017948801325309466613667646295736792664946584361763725138758710229076870947332195834178335711649351757866858431986641 : Int) * (5822324199478519543023286373687463226495448531860481819519575534501059338091290320973555871742383709640507987349712385877615286519399562104221905078875786827 : Int) = (3701839833266352028701971106660649774199391209381785956677697232597337005491577869812873371081873172059140388779974048327651174254366363211 : Int) * 1145126771547 * 5084436364729205035340503116537660634037651159796251619647992578940072127098206550836839084285658299867179419318950882784094088423420585402252241 := rfl
  have hBridge31 : (q11EdgeS003G005082F03LogY * q11EdgeS003G005082F03LogP6) = N3.frac (3701839833266352028701971106660649774199391209381785956677697232597337005491577869812873371081873172059140388779974048327651174254366363211) (5822324199478519543023286373687463226495448531860481819519575534501059338091290320973555871742383709640507987349712385877615286519399562104221905078875786827) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1145126771547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1145126771547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1311315322913655128773209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (45615143771 : Int) * (45615143771 : Int) * (1311315322913655128773209 : Int) = (2080741341249000100441 : Int) * 1145126771547 * 1145126771547 := rfl
  have hBridge36 : (q11EdgeS003G005082F03LogY * q11EdgeS003G005082F03LogY) = N3.frac (2080741341249000100441) (1311315322913655128773209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G005082F03LogY ^ 2) = (q11EdgeS003G005082F03LogY * q11EdgeS003G005082F03LogY) := pow_two q11EdgeS003G005082F03LogY
  have hBridge38 : (q11EdgeS003G005082F03LogY ^ 2) = N3.frac (2080741341249000100441) (1311315322913655128773209) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1311315322913655128773209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1311315322913655128773209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1311315322913655128773209 - (2080741341249000100441 : Int) * 1) * (1311315322913655128773209 : Int) = (1309234581572406128672768 : Int) * 1 * 1311315322913655128773209 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G005082F03LogY ^ 2)) = N3.frac (1309234581572406128672768) (1311315322913655128773209) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (5822324199478519543023286373687463226495448531860481819519575534501059338091290320973555871742383709640507987349712385877615286519399562104221905078875786827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1311315322913655128773209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5813085574372628705003851486671574715495269715826443442825834103518853342341035988964002889622606153096940659484915904059198851106267022912691629977401032704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1309234581572406128672768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3701839833266352028701971106660649774199391209381785956677697232597337005491577869812873371081873172059140388779974048327651174254366363211 : Int) * 1311315322913655128773209 * (5813085574372628705003851486671574715495269715826443442825834103518853342341035988964002889622606153096940659484915904059198851106267022912691629977401032704 : Int) = (3701839833266352028701971106660649774199391209381785956677697232597337005491577869812873371081873172059140388779974048327651174254366363211 : Int) * 5822324199478519543023286373687463226495448531860481819519575534501059338091290320973555871742383709640507987349712385877615286519399562104221905078875786827 * (1309234581572406128672768 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G005082F03LogY * q11EdgeS003G005082F03LogP6) / ((1 : Rat) - (q11EdgeS003G005082F03LogY ^ 2))) = N3.frac (3701839833266352028701971106660649774199391209381785956677697232597337005491577869812873371081873172059140388779974048327651174254366363211) (5813085574372628705003851486671574715495269715826443442825834103518853342341035988964002889622606153096940659484915904059198851106267022912691629977401032704) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5813085574372628705003851486671574715495269715826443442825834103518853342341035988964002889622606153096940659484915904059198851106267022912691629977401032704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2906542787186314352501925743335787357747634857913221721412917051759426671170517994482001444811303076548470329742457952029599425553133511456345814988700516352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (3701839833266352028701971106660649774199391209381785956677697232597337005491577869812873371081873172059140388779974048327651174254366363211 : Int) * (2906542787186314352501925743335787357747634857913221721412917051759426671170517994482001444811303076548470329742457952029599425553133511456345814988700516352 : Int) = (3701839833266352028701971106660649774199391209381785956677697232597337005491577869812873371081873172059140388779974048327651174254366363211 : Int) * 1 * 5813085574372628705003851486671574715495269715826443442825834103518853342341035988964002889622606153096940659484915904059198851106267022912691629977401032704 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G005082F03LogY * q11EdgeS003G005082F03LogP6) / ((1 : Rat) - (q11EdgeS003G005082F03LogY ^ 2)))) = N3.frac (3701839833266352028701971106660649774199391209381785956677697232597337005491577869812873371081873172059140388779974048327651174254366363211) (2906542787186314352501925743335787357747634857913221721412917051759426671170517994482001444811303076548470329742457952029599425553133511456345814988700516352) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS003G005082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS003G005082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G005082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G005082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1190741915319 : Int) * 549755813888 - (595370957659 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS003G005082F03LogUp - q11EdgeS003G005082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1190741915318 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (595370957659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1190741915318 : Int) = (1 : Int) * 1099511627776 * (595370957659 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G005082F03LogUp - q11EdgeS003G005082F03LogDown) / q11EdgeS003G005082F03LogDown) = N3.frac (1) (1190741915318) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (569808236973991363072637446608317131093790279980755954258173168367419004779595398242845725632319128239187876779710935042658428262936385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (2906542787186314352501925743335787357747634857913221721412917051759426671170517994482001444811303076548470329742457952029599425553133511456345814988700516352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1119018973066731025713241411184278132732839420296590362743973064927379268400649427875570556252351684471161076950846311531395778837956401910693138770649698795520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((45419679322184191942378591801028850357065179185575737507979590025669504445377702935483299480312451950110441962598323984503589278706712 : Int) * 2906542787186314352501925743335787357747634857913221721412917051759426671170517994482001444811303076548470329742457952029599425553133511456345814988700516352 - (3701839833266352028701971106660649774199391209381785956677697232597337005491577869812873371081873172059140388779974048327651174254366363211 : Int) * 569808236973991363072637446608317131093790279980755954258173168367419004779595398242845725632319128239187876779710935042658428262936385) * (1119018973066731025713241411184278132732839420296590362743973064927379268400649427875570556252351684471161076950846311531395778837956401910693138770649698795520 : Int) = (89197522278799029598102118808598947280371465973686106230668290185738772026703108588715763729462249858055905126999102711588955027494374011965804835151089991989 : Int) * 569808236973991363072637446608317131093790279980755954258173168367419004779595398242845725632319128239187876779710935042658428262936385 * 2906542787186314352501925743335787357747634857913221721412917051759426671170517994482001444811303076548470329742457952029599425553133511456345814988700516352 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G005082F03LogY * q11EdgeS003G005082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G005082F03LogY * q11EdgeS003G005082F03LogP6) / ((1 : Rat) - (q11EdgeS003G005082F03LogY ^ 2))))) = N3.frac (89197522278799029598102118808598947280371465973686106230668290185738772026703108588715763729462249858055905126999102711588955027494374011965804835151089991989) (1119018973066731025713241411184278132732839420296590362743973064927379268400649427875570556252351684471161076950846311531395778837956401910693138770649698795520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G005082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1119018973066731025713241411184278132732839420296590362743973064927379268400649427875570556252351684471161076950846311531395778837956401910693138770649698795520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (21343593083700771822228267883000910429627216726238066916350804613635621421826351697455798268363031091140004672066618185642161919364097631658423209584230400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((89197522278799029598102118808598947280371465973686106230668290185738772026703108588715763729462249858055905126999102711588955027494374011965804835151089991989 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 1119018973066731025713241411184278132732839420296590362743973064927379268400649427875570556252351684471161076950846311531395778837956401910693138770649698795520) * (21343593083700771822228267883000910429627216726238066916350804613635621421826351697455798268363031091140004672066618185642161919364097631658423209584230400000000000000000000 : Int) = (75672564566616992314205693260673273334036443157675777415489659363202272995032224454671955997349907734602369378542650531787380350245725273231880199727421100257134363534479009 : Int) * 1119018973066731025713241411184278132732839420296590362743973064927379268400649427875570556252351684471161076950846311531395778837956401910693138770649698795520 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G005082F03LogY * q11EdgeS003G005082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G005082F03LogY * q11EdgeS003G005082F03LogP6) / ((1 : Rat) - (q11EdgeS003G005082F03LogY ^ 2))))) + ((q11EdgeS003G005082F03LogK : Rat) * L2.lo)) = N3.frac (75672564566616992314205693260673273334036443157675777415489659363202272995032224454671955997349907734602369378542650531787380350245725273231880199727421100257134363534479009) (21343593083700771822228267883000910429627216726238066916350804613635621421826351697455798268363031091140004672066618185642161919364097631658423209584230400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (569808236973991363072637446608317131093790279980755954258173168367419004779595398242845725632319128239187876779710935042658428262936385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (2906542787186314352501925743335787357747634857913221721412917051759426671170517994482001444811303076548470329742457952029599425553133511456345814988700516352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1119018973066731025713241411184278132732839420296590362743973064927379268400649427875570556252351684471161076950846311531395778837956401910693138770649698795520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((45419679322184191942378591801028850357065179185575737507979590025669504445377702935483299480312451950110441962598323984503589278706712 : Int) * 2906542787186314352501925743335787357747634857913221721412917051759426671170517994482001444811303076548470329742457952029599425553133511456345814988700516352 + (3701839833266352028701971106660649774199391209381785956677697232597337005491577869812873371081873172059140388779974048327651174254366363211 : Int) * 569808236973991363072637446608317131093790279980755954258173168367419004779595398242845725632319128239187876779710935042658428262936385) * (1119018973066731025713241411184278132732839420296590362743973064927379268400649427875570556252351684471161076950846311531395778837956401910693138770649698795520 : Int) = (89197522278799032448518790423690009380889218102386432364199521409713958668529977688665257957977209613968400860041445197127054388074391224257209011013189664459 : Int) * 569808236973991363072637446608317131093790279980755954258173168367419004779595398242845725632319128239187876779710935042658428262936385 * 2906542787186314352501925743335787357747634857913221721412917051759426671170517994482001444811303076548470329742457952029599425553133511456345814988700516352 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G005082F03LogY * q11EdgeS003G005082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G005082F03LogY * q11EdgeS003G005082F03LogP6) / ((1 : Rat) - (q11EdgeS003G005082F03LogY ^ 2))))) = N3.frac (89197522278799032448518790423690009380889218102386432364199521409713958668529977688665257957977209613968400860041445197127054388074391224257209011013189664459) (1119018973066731025713241411184278132732839420296590362743973064927379268400649427875570556252351684471161076950846311531395778837956401910693138770649698795520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1119018973066731025713241411184278132732839420296590362743973064927379268400649427875570556252351684471161076950846311531395778837956401910693138770649698795520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1190741915318 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1119018973066731025713241411184278132732839420296590362743973064927379268400649427875570556252351684471161076950846311531395778837956401910693138770649698795520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((89197522278799032448518790423690009380889218102386432364199521409713958668529977688665257957977209613968400860041445197127054388074391224257209011013189664459 : Int) * 1190741915318 + (1 : Int) * 1119018973066731025713241411184278132732839420296590362743973064927379268400649427875570556252351684471161076950846311531395778837956401910693138770649698795520) * (1119018973066731025713241411184278132732839420296590362743973064927379268400649427875570556252351684471161076950846311531395778837956401910693138770649698795520 : Int) = (89197522279738798621751959411971650304657922691049871965300333057546070936885599962248834248626215024873053497387701323732572312813641776943829374214520209099 : Int) * 1119018973066731025713241411184278132732839420296590362743973064927379268400649427875570556252351684471161076950846311531395778837956401910693138770649698795520 * 1190741915318 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G005082F03LogY * q11EdgeS003G005082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G005082F03LogY * q11EdgeS003G005082F03LogP6) / ((1 : Rat) - (q11EdgeS003G005082F03LogY ^ 2))))) + ((q11EdgeS003G005082F03LogUp - q11EdgeS003G005082F03LogDown) / q11EdgeS003G005082F03LogDown)) = N3.frac (89197522279738798621751959411971650304657922691049871965300333057546070936885599962248834248626215024873053497387701323732572312813641776943829374214520209099) (1119018973066731025713241411184278132732839420296590362743973064927379268400649427875570556252351684471161076950846311531395778837956401910693138770649698795520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G005082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1119018973066731025713241411184278132732839420296590362743973064927379268400649427875570556252351684471161076950846311531395778837956401910693138770649698795520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (21343593083700771822228267883000910429627216726238066916350804613635621421826351697455798268363031091140004672066618185642161919364097631658423209584230400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((89197522279738798621751959411971650304657922691049871965300333057546070936885599962248834248626215024873053497387701323732572312813641776943829374214520209099 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 1119018973066731025713241411184278132732839420296590362743973064927379268400649427875570556252351684471161076950846311531395778837956401910693138770649698795520) * (21343593083700771822228267883000910429627216726238066916350804613635621421826351697455798268363031091140004672066618185642161919364097631658423209584230400000000000000000000 : Int) = (75672564566634916985936591840627541945045138069123019320669565063376418707386929439301967877483864878504098984248872246465180007496577845151035386061138679653639065031618911 : Int) * 1119018973066731025713241411184278132732839420296590362743973064927379268400649427875570556252351684471161076950846311531395778837956401910693138770649698795520 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G005082F03LogY * q11EdgeS003G005082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G005082F03LogY * q11EdgeS003G005082F03LogP6) / ((1 : Rat) - (q11EdgeS003G005082F03LogY ^ 2))))) + ((q11EdgeS003G005082F03LogUp - q11EdgeS003G005082F03LogDown) / q11EdgeS003G005082F03LogDown)) + ((q11EdgeS003G005082F03LogK : Rat) * L2.hi)) = N3.frac (75672564566634916985936591840627541945045138069123019320669565063376418707386929439301967877483864878504098984248872246465180007496577845151035386061138679653639065031618911) (21343593083700771822228267883000910429627216726238066916350804613635621421826351697455798268363031091140004672066618185642161919364097631658423209584230400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (21343593083700771822228267883000910429627216726238066916350804613635621421826351697455798268363031091140004672066618185642161919364097631658423209584230400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3898259506650 : Int) * 21343593083700771822228267883000910429627216726238066916350804613635621421826351697455798268363031091140004672066618185642161919364097631658423209584230400000000000000000000 ≤ (75672564566616992314205693260673273334036443157675777415489659363202272995032224454671955997349907734602369378542650531787380350245725273231880199727421100257134363534479009 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19786288989793984258254836305150782163956607167919231048549349996042561637126048933248711070017956498737168551722362413810081445688676388589214722398536206940751885693353984 rfl
  have hInt114 : (75672564566616992314205693260673273334036443157675777415489659363202272995032224454671955997349907734602369378542650531787380350245725273231880199727421100257134363534479009 : Int) * 1099511627776 < ((3898259506650 : Int)+1) * 21343593083700771822228267883000910429627216726238066916350804613635621421826351697455798268363031091140004672066618185642161919364097631658423209584230400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1557304093906787563973431577850128265670609558318835867801454617593059784700302764207087198345074592402836120344255771832080473675421243069208487185694193059248114306646015 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G005082F03LogY * q11EdgeS003G005082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G005082F03LogY * q11EdgeS003G005082F03LogP6) / ((1 : Rat) - (q11EdgeS003G005082F03LogY ^ 2))))) + ((q11EdgeS003G005082F03LogK : Rat) * L2.lo))) = N3.frac (3898259506650) 1099511627776 := root129_rdn_cert (3898259506650 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (21343593083700771822228267883000910429627216726238066916350804613635621421826351697455798268363031091140004672066618185642161919364097631658423209584230400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3898259506652 : Int)-1) * 21343593083700771822228267883000910429627216726238066916350804613635621421826351697455798268363031091140004672066618185642161919364097631658423209584230400000000000000000000 < (75672564566634916985936591840627541945045138069123019320669565063376418707386929439301967877483864878504098984248872246465180007496577845151035386061138679653639065031618911 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18151080898283961516711332551862567109054513551678726656854504243739691758105120664098329025269515959455659435801076742067712040951005957469196788531709874898029742114471935 rfl
  have hInt118 : (75672564566634916985936591840627541945045138069123019320669565063376418707386929439301967877483864878504098984248872246465180007496577845151035386061138679653639065031618911 : Int) * 1099511627776 ≤ (3898259506652 : Int) * 21343593083700771822228267883000910429627216726238066916350804613635621421826351697455798268363031091140004672066618185642161919364097631658423209584230400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3192512185416810305516935331138343320572703174559340259496300369895929663721231033357469243093515131684345236265541443574449878413091674189226421052520525101970257885528064 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G005082F03LogY * q11EdgeS003G005082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G005082F03LogY * q11EdgeS003G005082F03LogP6) / ((1 : Rat) - (q11EdgeS003G005082F03LogY ^ 2))))) + ((q11EdgeS003G005082F03LogUp - q11EdgeS003G005082F03LogDown) / q11EdgeS003G005082F03LogDown)) + ((q11EdgeS003G005082F03LogK : Rat) * L2.hi))) = N3.frac (3898259506652) 1099511627776 := root129_rup_cert (3898259506652 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G005082F03LogPositive.lo = N3.frac (1949129753325) (549755813888) := rfl
  have hBridge121 : q11EdgeS003G005082F03LogPositive.hi = N3.frac (974564876663) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3898259506650 : Int) * 549755813888 = (1949129753325 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G005082F03LogY * q11EdgeS003G005082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G005082F03LogY * q11EdgeS003G005082F03LogP6) / ((1 : Rat) - (q11EdgeS003G005082F03LogY ^ 2))))) + ((q11EdgeS003G005082F03LogK : Rat) * L2.lo))) = q11EdgeS003G005082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3898259506652 : Int) * 274877906944 = (974564876663 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G005082F03LogY * q11EdgeS003G005082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G005082F03LogY * q11EdgeS003G005082F03LogP6) / ((1 : Rat) - (q11EdgeS003G005082F03LogY ^ 2))))) + ((q11EdgeS003G005082F03LogUp - q11EdgeS003G005082F03LogDown) / q11EdgeS003G005082F03LogDown)) + ((q11EdgeS003G005082F03LogK : Rat) * L2.hi))) = q11EdgeS003G005082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G005082F03LogValue : QI := ⟨((1949129753325 : Rat) / 549755813888), ((974564876663 : Rat) / 274877906944)⟩
theorem q11EdgeS003G005082F03LogValue_exact : logI q11EdgeS003G005082F03LogArgument = q11EdgeS003G005082F03LogValue := by
  refine q11LogI082_exact q11EdgeS003G005082F03LogArgument q11EdgeS003G005082F03LogK q11EdgeS003G005082F03LogPositive q11EdgeS003G005082F03LogValue q11EdgeS003G005082F03LogK_exact q11EdgeS003G005082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G005082F03LogArgument = N3.frac (88260857550288704097126432443160347774121) (2546832302238645700942492969128025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2546832302238645700942492969128025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2546832302238645700942492969128024999999 rfl
  have hInt7 : (0 : Int) * 2546832302238645700942492969128025000000 < (88260857550288704097126432443160347774121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 88260857550288704097126432443160347774120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G005082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G005082F03LogPositive.lo = N3.frac (1949129753325) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G005082F03LogPositive.hi = N3.frac (974564876663) (274877906944) := rfl
  have hBridge11 : q11EdgeS003G005082F03LogValue.lo = N3.frac (1949129753325) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G005082F03LogValue.hi = N3.frac (974564876663) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1949129753325 : Int) * 549755813888 = (1949129753325 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G005082F03LogPositive.lo = q11EdgeS003G005082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (974564876663 : Int) * 274877906944 = (974564876663 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS003G005082F03LogPositive.hi = q11EdgeS003G005082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G005082F03AtanMagnitude : Rat := ((98960503160980927663 : Rat) / 3685208835000000000)
def q11EdgeS003G005082F03AtanReduced : Rat := ((3685208835000000000 : Rat) / 98960503160980927663)
def q11EdgeS003G005082F03AtanRatio : Rat := ((3685208835000000000 : Rat) / 98960503160980927663)
def q11EdgeS003G005082F03AtanDown : Rat := ((20472460403 : Rat) / 549755813888)
def q11EdgeS003G005082F03AtanUp : Rat := ((40944920807 : Rat) / 1099511627776)
def q11EdgeS003G005082F03AtanIndex : Nat := 0
theorem q11EdgeS003G005082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G005082F03AtanArgument = q11EdgeS003G005082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS003G005082F03AtanArgument = N3.frac (98960503160980927663) (3685208835000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3685208835000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3685208834999999999 rfl
  have hInt5 : (0 : Int) * 3685208835000000000 ≤ (98960503160980927663 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 98960503160980927663 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G005082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G005082F03AtanMagnitude = N3.frac (98960503160980927663) (3685208835000000000) := rfl
  have hInt8 : (3685208835000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3685208835000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (98960503160980927663 : Int) * 3685208835000000000 = (98960503160980927663 : Int) * 3685208835000000000 := rfl
  have hBridge11 : q11EdgeS003G005082F03AtanArgument = q11EdgeS003G005082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G005082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS003G005082F03AtanMagnitude = q11EdgeS003G005082F03AtanReduced := by
  have hBridge1 : q11EdgeS003G005082F03AtanMagnitude = N3.frac (98960503160980927663) (3685208835000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3685208835000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3685208834999999999 rfl
  have hInt5 : (1 : Int) * 3685208835000000000 < (98960503160980927663 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 95275294325980927662 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G005082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3685208835000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (98960503160980927663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (98960503160980927663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3685208835000000000 * (98960503160980927663 : Int) = (3685208835000000000 : Int) * 1 * (98960503160980927663 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G005082F03AtanMagnitude) = N3.frac (3685208835000000000) (98960503160980927663) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G005082F03AtanReduced = N3.frac (3685208835000000000) (98960503160980927663) := rfl
  have hInt14 : (98960503160980927663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (98960503160980927663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3685208835000000000 : Int) * 98960503160980927663 = (3685208835000000000 : Int) * 98960503160980927663 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G005082F03AtanMagnitude) = q11EdgeS003G005082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G005082F03AtanIndex_exact : atIdx q11EdgeS003G005082F03AtanReduced = q11EdgeS003G005082F03AtanIndex := by
  have hBridge1 : q11EdgeS003G005082F03AtanReduced = N3.frac (3685208835000000000) (98960503160980927663) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (98960503160980927663 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98960503160980927662 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (3685208835000000000 : Int) * 8 < (1 : Int) * 98960503160980927663 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 69478832480980927662 rfl
  have hBridge13 : q11EdgeS003G005082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G005082F03AtanIndex]
theorem q11EdgeS003G005082F03AtanRatio_exact : (q11EdgeS003G005082F03AtanReduced - (q11EdgeS003G005082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS003G005082F03AtanReduced * ((q11EdgeS003G005082F03AtanIndex : Rat) / 4)) = q11EdgeS003G005082F03AtanRatio := by
  have hBridge1 : q11EdgeS003G005082F03AtanReduced = N3.frac (3685208835000000000) (98960503160980927663) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G005082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G005082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G005082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G005082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (98960503160980927663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (98960503160980927663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3685208835000000000 : Int) * 1 - (0 : Int) * 98960503160980927663) * (98960503160980927663 : Int) = (3685208835000000000 : Int) * 98960503160980927663 * 1 := rfl
  have hBridge16 : (q11EdgeS003G005082F03AtanReduced - ((q11EdgeS003G005082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (3685208835000000000) (98960503160980927663) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (98960503160980927663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3685208835000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 98960503160980927663 * 1 := rfl
  have hBridge22 : (q11EdgeS003G005082F03AtanReduced * ((q11EdgeS003G005082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G005082F03AtanReduced * ((q11EdgeS003G005082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (98960503160980927663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (98960503160980927663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (3685208835000000000 : Int) * 1 * (98960503160980927663 : Int) = (3685208835000000000 : Int) * 98960503160980927663 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G005082F03AtanReduced - ((q11EdgeS003G005082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G005082F03AtanReduced * ((q11EdgeS003G005082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (3685208835000000000) (98960503160980927663) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G005082F03AtanRatio = N3.frac (3685208835000000000) (98960503160980927663) := rfl
  have hInt35 : (98960503160980927663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (98960503160980927663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3685208835000000000 : Int) * 98960503160980927663 = (3685208835000000000 : Int) * 98960503160980927663 := rfl
  have hBridge38 : ((q11EdgeS003G005082F03AtanReduced - ((q11EdgeS003G005082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G005082F03AtanReduced * ((q11EdgeS003G005082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G005082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G005082F03AtanDown_exact : rdn q11EdgeS003G005082F03AtanRatio = q11EdgeS003G005082F03AtanDown := by
  have hBridge1 : q11EdgeS003G005082F03AtanRatio = N3.frac (3685208835000000000) (98960503160980927663) := rfl
  have hInt2 : 0 < (98960503160980927663 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (40944920806 : Int) * 98960503160980927663 ≤ (3685208835000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17069848522050343622 rfl
  have hInt4 : (3685208835000000000 : Int) * 1099511627776 < ((40944920806 : Int)+1) * 98960503160980927663 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 81890654638930584040 rfl
  have hBridge5 : (rdn q11EdgeS003G005082F03AtanRatio) = N3.frac (40944920806) 1099511627776 := root129_rdn_cert (40944920806 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G005082F03AtanDown = N3.frac (20472460403) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (40944920806 : Int) * 549755813888 = (20472460403 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G005082F03AtanRatio) = q11EdgeS003G005082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G005082F03AtanUp_exact : rup q11EdgeS003G005082F03AtanRatio = q11EdgeS003G005082F03AtanUp := by
  have hBridge1 : q11EdgeS003G005082F03AtanRatio = N3.frac (3685208835000000000) (98960503160980927663) := rfl
  have hInt2 : 0 < (98960503160980927663 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((40944920807 : Int)-1) * 98960503160980927663 < (3685208835000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17069848522050343621 rfl
  have hInt4 : (3685208835000000000 : Int) * 1099511627776 ≤ (40944920807 : Int) * 98960503160980927663 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 81890654638930584041 rfl
  have hBridge5 : (rup q11EdgeS003G005082F03AtanRatio) = N3.frac (40944920807) 1099511627776 := root129_rup_cert (40944920807 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G005082F03AtanUp = N3.frac (40944920807) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (40944920807 : Int) * 1099511627776 = (40944920807 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G005082F03AtanRatio) = q11EdgeS003G005082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G005082F03AtanH0 : Rat := ((8733753187728425561925858239621662584869685944924569213196151361322207502564852511110315835645801177809918138501664216237 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS003G005082F03AtanH1 : Rat := ((9628962209198431501952213715474579900860268572815658105961506175964730123000052325754210950536347 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS003G005082F03AtanH2 : Rat := ((19112710618653086290191112342947646716705756201471879927734438176283340637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS003G005082F03AtanH3 : Rat := ((9033298723653968222992403265935878748411271360175 : Rat) / (693 * 2 ^ 156))
def q11EdgeS003G005082F03AtanH4 : Rat := ((3320773909225658604140303 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G005082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G005082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G005082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G005082F03AtanP1 : Rat := ((419121634952402922409 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G005082F03AtanP2 : Rat := ((175662944885175295039941919225203674363281 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G005082F03AtanP3 : Rat := ((73624140660828514101184602387052864233650442792987616721663929 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G005082F03AtanP4 : Rat := ((30857470205732133349104893189267178144209556609123087576347787499200707920761084961 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G005082F03AtanP5 : Rat := ((12933033363121512697670665536006719864110057822081162727958933567456648118906200427841637594337939791049 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G005082F03AtanP6 : Rat := ((5420514088045462513049503713156965407950863804665748626922114874186654565143792621910324053801408246517809742605354419717041 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G005082F03AtanH6_exact : hsum (-q11EdgeS003G005082F03AtanDown ^ 2) 6 0 = q11EdgeS003G005082F03AtanH6 := by
  have hBridge1 : q11EdgeS003G005082F03AtanDown = N3.frac (20472460403) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20472460403 : Int) * (20472460403 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (419121634952402922409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G005082F03AtanDown * q11EdgeS003G005082F03AtanDown) = N3.frac (419121634952402922409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082F03AtanDown ^ 2) = (q11EdgeS003G005082F03AtanDown * q11EdgeS003G005082F03AtanDown) := pow_two q11EdgeS003G005082F03AtanDown
  have hBridge8 : (q11EdgeS003G005082F03AtanDown ^ 2) = N3.frac (419121634952402922409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G005082F03AtanDown ^ 2)) = N3.frac (-419121634952402922409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (419121634952402922409) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G005082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G005082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G005082F03AtanH5_exact : hsum (-q11EdgeS003G005082F03AtanDown ^ 2) 5 1 = q11EdgeS003G005082F03AtanH5 := by
  have hBridge1 : q11EdgeS003G005082F03AtanDown = N3.frac (20472460403) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20472460403 : Int) * (20472460403 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (419121634952402922409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G005082F03AtanDown * q11EdgeS003G005082F03AtanDown) = N3.frac (419121634952402922409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082F03AtanDown ^ 2) = (q11EdgeS003G005082F03AtanDown * q11EdgeS003G005082F03AtanDown) := pow_two q11EdgeS003G005082F03AtanDown
  have hBridge8 : (q11EdgeS003G005082F03AtanDown ^ 2) = N3.frac (419121634952402922409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G005082F03AtanDown ^ 2)) = N3.frac (-419121634952402922409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (419121634952402922409) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G005082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G005082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-419121634952402922409 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G005082F03AtanDown ^ 2)) * q11EdgeS003G005082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G005082F03AtanDown ^ 2)) * q11EdgeS003G005082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G005082F03AtanDown ^ 2)) * q11EdgeS003G005082F03AtanH6)) = q11EdgeS003G005082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G005082F03AtanDown ^ 2) 5 0 q11EdgeS003G005082F03AtanH6 q11EdgeS003G005082F03AtanH5 q11EdgeS003G005082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_30444c9a83456843 : q11EdgeS003G005082F03AtanH4 = N3.frac (3320773909225658604140303) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G005082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082F03AtanH4_exact : hsum (-q11EdgeS003G005082F03AtanDown ^ 2) 4 2 = q11EdgeS003G005082F03AtanH4 := by
  have hBridge1 : q11EdgeS003G005082F03AtanDown = N3.frac (20472460403) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20472460403 : Int) * (20472460403 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (419121634952402922409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G005082F03AtanDown * q11EdgeS003G005082F03AtanDown) = N3.frac (419121634952402922409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082F03AtanDown ^ 2) = (q11EdgeS003G005082F03AtanDown * q11EdgeS003G005082F03AtanDown) := pow_two q11EdgeS003G005082F03AtanDown
  have hBridge8 : (q11EdgeS003G005082F03AtanDown ^ 2) = N3.frac (419121634952402922409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G005082F03AtanDown ^ 2)) = N3.frac (-419121634952402922409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (419121634952402922409) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G005082F03AtanH4 = N3.frac (3320773909225658604140303) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_30444c9a83456843
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G005082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-419121634952402922409 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-419121634952402922409 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G005082F03AtanDown ^ 2)) * q11EdgeS003G005082F03AtanH5) = N3.frac (-419121634952402922409) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-419121634952402922409 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3320773909225658604140303 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G005082F03AtanDown ^ 2)) * q11EdgeS003G005082F03AtanH5)) = N3.frac (3320773909225658604140303) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3320773909225658604140303 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3320773909225658604140303 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G005082F03AtanDown ^ 2)) * q11EdgeS003G005082F03AtanH5)) = q11EdgeS003G005082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G005082F03AtanDown ^ 2) 4 1 q11EdgeS003G005082F03AtanH5 q11EdgeS003G005082F03AtanH4 q11EdgeS003G005082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2a6bbab1fe3c5b93 : q11EdgeS003G005082F03AtanH3 = N3.frac (9033298723653968222992403265935878748411271360175) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G005082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082F03AtanH3_exact : hsum (-q11EdgeS003G005082F03AtanDown ^ 2) 3 3 = q11EdgeS003G005082F03AtanH3 := by
  have hBridge1 : q11EdgeS003G005082F03AtanDown = N3.frac (20472460403) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20472460403 : Int) * (20472460403 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (419121634952402922409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G005082F03AtanDown * q11EdgeS003G005082F03AtanDown) = N3.frac (419121634952402922409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082F03AtanDown ^ 2) = (q11EdgeS003G005082F03AtanDown * q11EdgeS003G005082F03AtanDown) := pow_two q11EdgeS003G005082F03AtanDown
  have hBridge8 : (q11EdgeS003G005082F03AtanDown ^ 2) = N3.frac (419121634952402922409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G005082F03AtanDown ^ 2)) = N3.frac (-419121634952402922409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (419121634952402922409) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G005082F03AtanH3 = N3.frac (9033298723653968222992403265935878748411271360175) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2a6bbab1fe3c5b93
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G005082F03AtanH4 = N3.frac (3320773909225658604140303) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_30444c9a83456843
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-419121634952402922409 : Int) * (3320773909225658604140303 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-1391808190141940484699519499446062244258749927 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G005082F03AtanDown ^ 2)) * q11EdgeS003G005082F03AtanH4) = N3.frac (-1391808190141940484699519499446062244258749927) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-1391808190141940484699519499446062244258749927 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9033298723653968222992403265935878748411271360175 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G005082F03AtanDown ^ 2)) * q11EdgeS003G005082F03AtanH4)) = N3.frac (9033298723653968222992403265935878748411271360175) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9033298723653968222992403265935878748411271360175 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9033298723653968222992403265935878748411271360175 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G005082F03AtanDown ^ 2)) * q11EdgeS003G005082F03AtanH4)) = q11EdgeS003G005082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G005082F03AtanDown ^ 2) 3 2 q11EdgeS003G005082F03AtanH4 q11EdgeS003G005082F03AtanH3 q11EdgeS003G005082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_30670700be526dd3 : q11EdgeS003G005082F03AtanH2 = N3.frac (19112710618653086290191112342947646716705756201471879927734438176283340637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G005082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082F03AtanH2_exact : hsum (-q11EdgeS003G005082F03AtanDown ^ 2) 2 4 = q11EdgeS003G005082F03AtanH2 := by
  have hBridge1 : q11EdgeS003G005082F03AtanDown = N3.frac (20472460403) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20472460403 : Int) * (20472460403 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (419121634952402922409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G005082F03AtanDown * q11EdgeS003G005082F03AtanDown) = N3.frac (419121634952402922409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082F03AtanDown ^ 2) = (q11EdgeS003G005082F03AtanDown * q11EdgeS003G005082F03AtanDown) := pow_two q11EdgeS003G005082F03AtanDown
  have hBridge8 : (q11EdgeS003G005082F03AtanDown ^ 2) = N3.frac (419121634952402922409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G005082F03AtanDown ^ 2)) = N3.frac (-419121634952402922409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (419121634952402922409) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G005082F03AtanH2 = N3.frac (19112710618653086290191112342947646716705756201471879927734438176283340637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_30670700be526dd3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G005082F03AtanH3 = N3.frac (9033298723653968222992403265935878748411271360175) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2a6bbab1fe3c5b93
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-419121634952402922409 : Int) * (9033298723653968222992403265935878748411271360175 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-3786050930071305715606181456853567497743573876886320635215794417661575 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G005082F03AtanDown ^ 2)) * q11EdgeS003G005082F03AtanH3) = N3.frac (-3786050930071305715606181456853567497743573876886320635215794417661575) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-3786050930071305715606181456853567497743573876886320635215794417661575 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19112710618653086290191112342947646716705756201471879927734438176283340637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G005082F03AtanDown ^ 2)) * q11EdgeS003G005082F03AtanH3)) = N3.frac (19112710618653086290191112342947646716705756201471879927734438176283340637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19112710618653086290191112342947646716705756201471879927734438176283340637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19112710618653086290191112342947646716705756201471879927734438176283340637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G005082F03AtanDown ^ 2)) * q11EdgeS003G005082F03AtanH3)) = q11EdgeS003G005082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G005082F03AtanDown ^ 2) 2 3 q11EdgeS003G005082F03AtanH3 q11EdgeS003G005082F03AtanH2 q11EdgeS003G005082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_5688535c8958b9d9 : q11EdgeS003G005082F03AtanH1 = N3.frac (9628962209198431501952213715474579900860268572815658105961506175964730123000052325754210950536347) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G005082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082F03AtanH1_exact : hsum (-q11EdgeS003G005082F03AtanDown ^ 2) 1 5 = q11EdgeS003G005082F03AtanH1 := by
  have hBridge1 : q11EdgeS003G005082F03AtanDown = N3.frac (20472460403) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20472460403 : Int) * (20472460403 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (419121634952402922409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G005082F03AtanDown * q11EdgeS003G005082F03AtanDown) = N3.frac (419121634952402922409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082F03AtanDown ^ 2) = (q11EdgeS003G005082F03AtanDown * q11EdgeS003G005082F03AtanDown) := pow_two q11EdgeS003G005082F03AtanDown
  have hBridge8 : (q11EdgeS003G005082F03AtanDown ^ 2) = N3.frac (419121634952402922409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G005082F03AtanDown ^ 2)) = N3.frac (-419121634952402922409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (419121634952402922409) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G005082F03AtanH1 = N3.frac (9628962209198431501952213715474579900860268572815658105961506175964730123000052325754210950536347) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_5688535c8958b9d9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G005082F03AtanH2 = N3.frac (19112710618653086290191112342947646716705756201471879927734438176283340637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_30670700be526dd3
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-419121634952402922409 : Int) * (19112710618653086290191112342947646716705756201471879927734438176283340637 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-8010550522862033853450622907579053694902221410646383447997953076925280424322030794700027634533 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G005082F03AtanDown ^ 2)) * q11EdgeS003G005082F03AtanH2) = N3.frac (-8010550522862033853450622907579053694902221410646383447997953076925280424322030794700027634533) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-8010550522862033853450622907579053694902221410646383447997953076925280424322030794700027634533 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9628962209198431501952213715474579900860268572815658105961506175964730123000052325754210950536347 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G005082F03AtanDown ^ 2)) * q11EdgeS003G005082F03AtanH2)) = N3.frac (9628962209198431501952213715474579900860268572815658105961506175964730123000052325754210950536347) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9628962209198431501952213715474579900860268572815658105961506175964730123000052325754210950536347 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9628962209198431501952213715474579900860268572815658105961506175964730123000052325754210950536347 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G005082F03AtanDown ^ 2)) * q11EdgeS003G005082F03AtanH2)) = q11EdgeS003G005082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G005082F03AtanDown ^ 2) 1 4 q11EdgeS003G005082F03AtanH2 q11EdgeS003G005082F03AtanH1 q11EdgeS003G005082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e090f1bedd4ea48e : q11EdgeS003G005082F03AtanH0 = N3.frac (8733753187728425561925858239621662584869685944924569213196151361322207502564852511110315835645801177809918138501664216237) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G005082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082F03AtanH0_exact : hsum (-q11EdgeS003G005082F03AtanDown ^ 2) 0 6 = q11EdgeS003G005082F03AtanH0 := by
  have hBridge1 : q11EdgeS003G005082F03AtanDown = N3.frac (20472460403) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20472460403 : Int) * (20472460403 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (419121634952402922409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G005082F03AtanDown * q11EdgeS003G005082F03AtanDown) = N3.frac (419121634952402922409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082F03AtanDown ^ 2) = (q11EdgeS003G005082F03AtanDown * q11EdgeS003G005082F03AtanDown) := pow_two q11EdgeS003G005082F03AtanDown
  have hBridge8 : (q11EdgeS003G005082F03AtanDown ^ 2) = N3.frac (419121634952402922409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G005082F03AtanDown ^ 2)) = N3.frac (-419121634952402922409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (419121634952402922409) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G005082F03AtanH0 = N3.frac (8733753187728425561925858239621662584869685944924569213196151361322207502564852511110315835645801177809918138501664216237) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e090f1bedd4ea48e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G005082F03AtanH1 = N3.frac (9628962209198431501952213715474579900860268572815658105961506175964730123000052325754210950536347) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_5688535c8958b9d9
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-419121634952402922409 : Int) * (9628962209198431501952213715474579900860268572815658105961506175964730123000052325754210950536347 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-4035706384014148189141692986185212544797035693848239888062184003323757482368914076911849037477714695359684628775299923 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G005082F03AtanDown ^ 2)) * q11EdgeS003G005082F03AtanH1) = N3.frac (-4035706384014148189141692986185212544797035693848239888062184003323757482368914076911849037477714695359684628775299923) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-4035706384014148189141692986185212544797035693848239888062184003323757482368914076911849037477714695359684628775299923 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8733753187728425561925858239621662584869685944924569213196151361322207502564852511110315835645801177809918138501664216237 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G005082F03AtanDown ^ 2)) * q11EdgeS003G005082F03AtanH1)) = N3.frac (8733753187728425561925858239621662584869685944924569213196151361322207502564852511110315835645801177809918138501664216237) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8733753187728425561925858239621662584869685944924569213196151361322207502564852511110315835645801177809918138501664216237 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8733753187728425561925858239621662584869685944924569213196151361322207502564852511110315835645801177809918138501664216237 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G005082F03AtanDown ^ 2)) * q11EdgeS003G005082F03AtanH1)) = q11EdgeS003G005082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G005082F03AtanDown ^ 2) 0 5 q11EdgeS003G005082F03AtanH1 q11EdgeS003G005082F03AtanH0 q11EdgeS003G005082F03AtanH1_exact hBridge33
theorem q11EdgeS003G005082F03AtanP0_exact : (q11EdgeS003G005082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G005082F03AtanP0 := by
  have hBridge1 : q11EdgeS003G005082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G005082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a831a0a6799f3014 : q11EdgeS003G005082F03AtanP1 = N3.frac (419121634952402922409) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G005082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082F03AtanP1_exact : (q11EdgeS003G005082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G005082F03AtanP1 := by
  have hBridge1 : q11EdgeS003G005082F03AtanP1 = N3.frac (419121634952402922409) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a831a0a6799f3014
  have hBridge2 : q11EdgeS003G005082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G005082F03AtanDown = N3.frac (20472460403) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20472460403 : Int) * (20472460403 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (419121634952402922409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G005082F03AtanDown * q11EdgeS003G005082F03AtanDown) = N3.frac (419121634952402922409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082F03AtanDown ^ 2) = (q11EdgeS003G005082F03AtanDown * q11EdgeS003G005082F03AtanDown) := pow_two q11EdgeS003G005082F03AtanDown
  have hBridge10 : (q11EdgeS003G005082F03AtanDown ^ 2) = N3.frac (419121634952402922409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (419121634952402922409 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (419121634952402922409 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G005082F03AtanP0 * (q11EdgeS003G005082F03AtanDown ^ 2)) = N3.frac (419121634952402922409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (419121634952402922409 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (419121634952402922409 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G005082F03AtanP0 * (q11EdgeS003G005082F03AtanDown ^ 2)) = q11EdgeS003G005082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082F03AtanDown ^ 2) 0 q11EdgeS003G005082F03AtanP0 q11EdgeS003G005082F03AtanP1 q11EdgeS003G005082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_45e240ed5bb1665d : q11EdgeS003G005082F03AtanP2 = N3.frac (175662944885175295039941919225203674363281) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G005082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082F03AtanP2_exact : (q11EdgeS003G005082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G005082F03AtanP2 := by
  have hBridge1 : q11EdgeS003G005082F03AtanP2 = N3.frac (175662944885175295039941919225203674363281) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_45e240ed5bb1665d
  have hBridge2 : q11EdgeS003G005082F03AtanP1 = N3.frac (419121634952402922409) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a831a0a6799f3014
  have hBridge3 : q11EdgeS003G005082F03AtanDown = N3.frac (20472460403) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20472460403 : Int) * (20472460403 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (419121634952402922409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G005082F03AtanDown * q11EdgeS003G005082F03AtanDown) = N3.frac (419121634952402922409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082F03AtanDown ^ 2) = (q11EdgeS003G005082F03AtanDown * q11EdgeS003G005082F03AtanDown) := pow_two q11EdgeS003G005082F03AtanDown
  have hBridge10 : (q11EdgeS003G005082F03AtanDown ^ 2) = N3.frac (419121634952402922409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (419121634952402922409 : Int) * (419121634952402922409 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (175662944885175295039941919225203674363281 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G005082F03AtanP1 * (q11EdgeS003G005082F03AtanDown ^ 2)) = N3.frac (175662944885175295039941919225203674363281) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (175662944885175295039941919225203674363281 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (175662944885175295039941919225203674363281 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G005082F03AtanP1 * (q11EdgeS003G005082F03AtanDown ^ 2)) = q11EdgeS003G005082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082F03AtanDown ^ 2) 1 q11EdgeS003G005082F03AtanP1 q11EdgeS003G005082F03AtanP2 q11EdgeS003G005082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f654ec74d836623a : q11EdgeS003G005082F03AtanP3 = N3.frac (73624140660828514101184602387052864233650442792987616721663929) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G005082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082F03AtanP3_exact : (q11EdgeS003G005082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G005082F03AtanP3 := by
  have hBridge1 : q11EdgeS003G005082F03AtanP3 = N3.frac (73624140660828514101184602387052864233650442792987616721663929) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f654ec74d836623a
  have hBridge2 : q11EdgeS003G005082F03AtanP2 = N3.frac (175662944885175295039941919225203674363281) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_45e240ed5bb1665d
  have hBridge3 : q11EdgeS003G005082F03AtanDown = N3.frac (20472460403) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20472460403 : Int) * (20472460403 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (419121634952402922409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G005082F03AtanDown * q11EdgeS003G005082F03AtanDown) = N3.frac (419121634952402922409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082F03AtanDown ^ 2) = (q11EdgeS003G005082F03AtanDown * q11EdgeS003G005082F03AtanDown) := pow_two q11EdgeS003G005082F03AtanDown
  have hBridge10 : (q11EdgeS003G005082F03AtanDown ^ 2) = N3.frac (419121634952402922409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (175662944885175295039941919225203674363281 : Int) * (419121634952402922409 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (73624140660828514101184602387052864233650442792987616721663929 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G005082F03AtanP2 * (q11EdgeS003G005082F03AtanDown ^ 2)) = N3.frac (73624140660828514101184602387052864233650442792987616721663929) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (73624140660828514101184602387052864233650442792987616721663929 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (73624140660828514101184602387052864233650442792987616721663929 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G005082F03AtanP2 * (q11EdgeS003G005082F03AtanDown ^ 2)) = q11EdgeS003G005082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082F03AtanDown ^ 2) 2 q11EdgeS003G005082F03AtanP2 q11EdgeS003G005082F03AtanP3 q11EdgeS003G005082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_5a998537f21b46d1 : q11EdgeS003G005082F03AtanP4 = N3.frac (30857470205732133349104893189267178144209556609123087576347787499200707920761084961) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G005082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082F03AtanP4_exact : (q11EdgeS003G005082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G005082F03AtanP4 := by
  have hBridge1 : q11EdgeS003G005082F03AtanP4 = N3.frac (30857470205732133349104893189267178144209556609123087576347787499200707920761084961) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_5a998537f21b46d1
  have hBridge2 : q11EdgeS003G005082F03AtanP3 = N3.frac (73624140660828514101184602387052864233650442792987616721663929) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f654ec74d836623a
  have hBridge3 : q11EdgeS003G005082F03AtanDown = N3.frac (20472460403) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20472460403 : Int) * (20472460403 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (419121634952402922409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G005082F03AtanDown * q11EdgeS003G005082F03AtanDown) = N3.frac (419121634952402922409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082F03AtanDown ^ 2) = (q11EdgeS003G005082F03AtanDown * q11EdgeS003G005082F03AtanDown) := pow_two q11EdgeS003G005082F03AtanDown
  have hBridge10 : (q11EdgeS003G005082F03AtanDown ^ 2) = N3.frac (419121634952402922409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (73624140660828514101184602387052864233650442792987616721663929 : Int) * (419121634952402922409 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (30857470205732133349104893189267178144209556609123087576347787499200707920761084961 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G005082F03AtanP3 * (q11EdgeS003G005082F03AtanDown ^ 2)) = N3.frac (30857470205732133349104893189267178144209556609123087576347787499200707920761084961) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (30857470205732133349104893189267178144209556609123087576347787499200707920761084961 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (30857470205732133349104893189267178144209556609123087576347787499200707920761084961 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G005082F03AtanP3 * (q11EdgeS003G005082F03AtanDown ^ 2)) = q11EdgeS003G005082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082F03AtanDown ^ 2) 3 q11EdgeS003G005082F03AtanP3 q11EdgeS003G005082F03AtanP4 q11EdgeS003G005082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f5fadaa7b2aa0eeb : q11EdgeS003G005082F03AtanP5 = N3.frac (12933033363121512697670665536006719864110057822081162727958933567456648118906200427841637594337939791049) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G005082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082F03AtanP5_exact : (q11EdgeS003G005082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G005082F03AtanP5 := by
  have hBridge1 : q11EdgeS003G005082F03AtanP5 = N3.frac (12933033363121512697670665536006719864110057822081162727958933567456648118906200427841637594337939791049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_f5fadaa7b2aa0eeb
  have hBridge2 : q11EdgeS003G005082F03AtanP4 = N3.frac (30857470205732133349104893189267178144209556609123087576347787499200707920761084961) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_5a998537f21b46d1
  have hBridge3 : q11EdgeS003G005082F03AtanDown = N3.frac (20472460403) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20472460403 : Int) * (20472460403 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (419121634952402922409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G005082F03AtanDown * q11EdgeS003G005082F03AtanDown) = N3.frac (419121634952402922409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082F03AtanDown ^ 2) = (q11EdgeS003G005082F03AtanDown * q11EdgeS003G005082F03AtanDown) := pow_two q11EdgeS003G005082F03AtanDown
  have hBridge10 : (q11EdgeS003G005082F03AtanDown ^ 2) = N3.frac (419121634952402922409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (30857470205732133349104893189267178144209556609123087576347787499200707920761084961 : Int) * (419121634952402922409 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (12933033363121512697670665536006719864110057822081162727958933567456648118906200427841637594337939791049 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G005082F03AtanP4 * (q11EdgeS003G005082F03AtanDown ^ 2)) = N3.frac (12933033363121512697670665536006719864110057822081162727958933567456648118906200427841637594337939791049) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12933033363121512697670665536006719864110057822081162727958933567456648118906200427841637594337939791049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (12933033363121512697670665536006719864110057822081162727958933567456648118906200427841637594337939791049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G005082F03AtanP4 * (q11EdgeS003G005082F03AtanDown ^ 2)) = q11EdgeS003G005082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082F03AtanDown ^ 2) 4 q11EdgeS003G005082F03AtanP4 q11EdgeS003G005082F03AtanP5 q11EdgeS003G005082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_42bcb1770c7195f1 : q11EdgeS003G005082F03AtanP6 = N3.frac (5420514088045462513049503713156965407950863804665748626922114874186654565143792621910324053801408246517809742605354419717041) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G005082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082F03AtanP6_exact : (q11EdgeS003G005082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G005082F03AtanP6 := by
  have hBridge1 : q11EdgeS003G005082F03AtanP6 = N3.frac (5420514088045462513049503713156965407950863804665748626922114874186654565143792621910324053801408246517809742605354419717041) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_42bcb1770c7195f1
  have hBridge2 : q11EdgeS003G005082F03AtanP5 = N3.frac (12933033363121512697670665536006719864110057822081162727958933567456648118906200427841637594337939791049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_f5fadaa7b2aa0eeb
  have hBridge3 : q11EdgeS003G005082F03AtanDown = N3.frac (20472460403) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20472460403 : Int) * (20472460403 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (419121634952402922409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G005082F03AtanDown * q11EdgeS003G005082F03AtanDown) = N3.frac (419121634952402922409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082F03AtanDown ^ 2) = (q11EdgeS003G005082F03AtanDown * q11EdgeS003G005082F03AtanDown) := pow_two q11EdgeS003G005082F03AtanDown
  have hBridge10 : (q11EdgeS003G005082F03AtanDown ^ 2) = N3.frac (419121634952402922409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12933033363121512697670665536006719864110057822081162727958933567456648118906200427841637594337939791049 : Int) * (419121634952402922409 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (5420514088045462513049503713156965407950863804665748626922114874186654565143792621910324053801408246517809742605354419717041 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G005082F03AtanP5 * (q11EdgeS003G005082F03AtanDown ^ 2)) = N3.frac (5420514088045462513049503713156965407950863804665748626922114874186654565143792621910324053801408246517809742605354419717041) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5420514088045462513049503713156965407950863804665748626922114874186654565143792621910324053801408246517809742605354419717041 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (5420514088045462513049503713156965407950863804665748626922114874186654565143792621910324053801408246517809742605354419717041 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G005082F03AtanP5 * (q11EdgeS003G005082F03AtanDown ^ 2)) = q11EdgeS003G005082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082F03AtanDown ^ 2) 5 q11EdgeS003G005082F03AtanP5 q11EdgeS003G005082F03AtanP6 q11EdgeS003G005082F03AtanP5_exact hBridge19
def q11EdgeS003G005082F03AtanSeries : QI := ⟨((702512358454386962200913603387921073602371602899332687401619030173465867746576891516783187985483047798687175620247841702838964662881493791725993824246650597 : Rat) / (45045 * 2 ^ 507)), ((702512358471552388195650474231621804451779498070219187919887107376379828869298700401918982569772223784334248367082081522978005669051478136207152953317566747 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS003G005082F03AtanShifted : QI := ⟨((702512358454386962200913603387921073602371602899332687401619030173465867746576891516783187985483047798687175620247841702838964662881493791725993824246650597 : Rat) / (45045 * 2 ^ 507)), ((702512358471552388195650474231621804451779498070219187919887107376379828869298700401918982569772223784334248367082081522978005669051478136207152953317566747 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS003G005082F03AtanPositive : QI := ⟨((552063847617299722331423747433397068413122072291615425227670178809443857736341846750966961488458320352909318712428472124521549036396133498857224944673720584042753167288721 : Rat) / (859165191650390625 * 2 ^ 507)), ((552063847617627126851250727909788231773558400002773986761744794429482467571504538231178326550677563551179465837376578233870046866702121584023997435643968557852105993524847 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS003G005082F03AtanValue : QI := ⟨((843091408263 : Rat) / 549755813888), ((105386426033 : Rat) / 68719476736)⟩
private theorem root158SharedFracBridge_644318d87e469a03 : q11EdgeS003G005082F03AtanSeries.lo = N3.frac (702512358454386962200913603387921073602371602899332687401619030173465867746576891516783187985483047798687175620247841702838964662881493791725993824246650597) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G005082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f24569ae35a53810 : q11EdgeS003G005082F03AtanSeries.hi = N3.frac (702512358471552388195650474231621804451779498070219187919887107376379828869298700401918982569772223784334248367082081522978005669051478136207152953317566747) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G005082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082F03AtanSeries_exact : atser q11EdgeS003G005082F03AtanRatio = q11EdgeS003G005082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G005082F03AtanRatio q11EdgeS003G005082F03AtanDown q11EdgeS003G005082F03AtanUp q11EdgeS003G005082F03AtanH0 q11EdgeS003G005082F03AtanP6 q11EdgeS003G005082F03AtanSeries
    q11EdgeS003G005082F03AtanDown_exact q11EdgeS003G005082F03AtanUp_exact q11EdgeS003G005082F03AtanH0_exact q11EdgeS003G005082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G005082F03AtanDown = N3.frac (20472460403) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G005082F03AtanUp = N3.frac (40944920807) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G005082F03AtanH0 = N3.frac (8733753187728425561925858239621662584869685944924569213196151361322207502564852511110315835645801177809918138501664216237) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e090f1bedd4ea48e
  have hBridge7 : q11EdgeS003G005082F03AtanP6 = N3.frac (5420514088045462513049503713156965407950863804665748626922114874186654565143792621910324053801408246517809742605354419717041) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_42bcb1770c7195f1
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (20472460403 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20472460403 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G005082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (20472460403 : Int) * (8733753187728425561925858239621662584869685944924569213196151361322207502564852511110315835645801177809918138501664216237 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (178801416305345217834060157232445772969771272422513882038991073816663438820808463973241058510082520545924311351146790416514012163511 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G005082F03AtanDown * q11EdgeS003G005082F03AtanH0) = N3.frac (178801416305345217834060157232445772969771272422513882038991073816663438820808463973241058510082520545924311351146790416514012163511) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (20472460403 : Int) * (5420514088045462513049503713156965407950863804665748626922114874186654565143792621910324053801408246517809742605354419717041 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (110971260031414386962226835546407444437914800610665465415014616526803612415945478453302659408347771952473522589775740413438164336827523 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G005082F03AtanDown * q11EdgeS003G005082F03AtanP6) = N3.frac (110971260031414386962226835546407444437914800610665465415014616526803612415945478453302659408347771952473522589775740413438164336827523) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (110971260031414386962226835546407444437914800610665465415014616526803612415945478453302659408347771952473522589775740413438164336827523 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (110971260031414386962226835546407444437914800610665465415014616526803612415945478453302659408347771952473522589775740413438164336827523 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G005082F03AtanDown * q11EdgeS003G005082F03AtanP6) / (13 : Rat)) = N3.frac (110971260031414386962226835546407444437914800610665465415014616526803612415945478453302659408347771952473522589775740413438164336827523) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((178801416305345217834060157232445772969771272422513882038991073816663438820808463973241058510082520545924311351146790416514012163511 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (110971260031414386962226835546407444437914800610665465415014616526803612415945478453302659408347771952473522589775740413438164336827523 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (702512358454386962200913603387921073602371602899332687401619030173465867746576891516783187985483047798687175620247841702838964662881493791725993824246650597 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G005082F03AtanDown * q11EdgeS003G005082F03AtanH0) - ((q11EdgeS003G005082F03AtanDown * q11EdgeS003G005082F03AtanP6) / (13 : Rat))) = N3.frac (702512358454386962200913603387921073602371602899332687401619030173465867746576891516783187985483047798687175620247841702838964662881493791725993824246650597) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((178801416305345217834060157232445772969771272422513882038991073816663438820808463973241058510082520545924311351146790416514012163511 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (110971260031414386962226835546407444437914800610665465415014616526803612415945478453302659408347771952473522589775740413438164336827523 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (702512358454386962969944435405622775250603573235936277356368598405377543072628184047532222027985213480074605320097901333480476210027374856852472678461384987 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G005082F03AtanDown * q11EdgeS003G005082F03AtanH0) + ((q11EdgeS003G005082F03AtanDown * q11EdgeS003G005082F03AtanP6) / (13 : Rat))) = N3.frac (702512358454386962969944435405622775250603573235936277356368598405377543072628184047532222027985213480074605320097901333480476210027374856852472678461384987) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((40944920807 : Int) * 549755813888 - (20472460403 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS003G005082F03AtanUp - q11EdgeS003G005082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((702512358454386962969944435405622775250603573235936277356368598405377543072628184047532222027985213480074605320097901333480476210027374856852472678461384987 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (702512358471552388195650474231621804451779498070219187919887107376379828869298700401918982569772223784334248367082081522978005669051478136207152953317566747 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G005082F03AtanDown * q11EdgeS003G005082F03AtanH0) + ((q11EdgeS003G005082F03AtanDown * q11EdgeS003G005082F03AtanP6) / (13 : Rat))) + (q11EdgeS003G005082F03AtanUp - q11EdgeS003G005082F03AtanDown)) = N3.frac (702512358471552388195650474231621804451779498070219187919887107376379828869298700401918982569772223784334248367082081522978005669051478136207152953317566747) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G005082F03AtanSeries.lo = N3.frac (702512358454386962200913603387921073602371602899332687401619030173465867746576891516783187985483047798687175620247841702838964662881493791725993824246650597) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_644318d87e469a03
  have hBridge52 : q11EdgeS003G005082F03AtanSeries.hi = N3.frac (702512358471552388195650474231621804451779498070219187919887107376379828869298700401918982569772223784334248367082081522978005669051478136207152953317566747) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f24569ae35a53810
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (702512358454386962200913603387921073602371602899332687401619030173465867746576891516783187985483047798687175620247841702838964662881493791725993824246650597 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (702512358454386962200913603387921073602371602899332687401619030173465867746576891516783187985483047798687175620247841702838964662881493791725993824246650597 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G005082F03AtanDown * q11EdgeS003G005082F03AtanH0) - ((q11EdgeS003G005082F03AtanDown * q11EdgeS003G005082F03AtanP6) / (13 : Rat))) = q11EdgeS003G005082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (702512358471552388195650474231621804451779498070219187919887107376379828869298700401918982569772223784334248367082081522978005669051478136207152953317566747 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (702512358471552388195650474231621804451779498070219187919887107376379828869298700401918982569772223784334248367082081522978005669051478136207152953317566747 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G005082F03AtanDown * q11EdgeS003G005082F03AtanH0) + ((q11EdgeS003G005082F03AtanDown * q11EdgeS003G005082F03AtanP6) / (13 : Rat))) + (q11EdgeS003G005082F03AtanUp - q11EdgeS003G005082F03AtanDown)) = q11EdgeS003G005082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a4eef7c2aa9bb175 : q11EdgeS003G005082F03AtanShifted.lo = N3.frac (702512358454386962200913603387921073602371602899332687401619030173465867746576891516783187985483047798687175620247841702838964662881493791725993824246650597) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G005082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_eb6f6b1e31a62fe8 : q11EdgeS003G005082F03AtanShifted.hi = N3.frac (702512358471552388195650474231621804451779498070219187919887107376379828869298700401918982569772223784334248367082081522978005669051478136207152953317566747) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G005082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082F03AtanShifted_exact : atanS q11EdgeS003G005082F03AtanReduced = q11EdgeS003G005082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G005082F03AtanReduced q11EdgeS003G005082F03AtanRatio q11EdgeS003G005082F03AtanIndex q11EdgeS003G005082F03AtanSeries q11EdgeS003G005082F03AtanShifted
    q11EdgeS003G005082F03AtanIndex_exact q11EdgeS003G005082F03AtanRatio_exact q11EdgeS003G005082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G005082F03AtanSeries.lo = N3.frac (702512358454386962200913603387921073602371602899332687401619030173465867746576891516783187985483047798687175620247841702838964662881493791725993824246650597) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_644318d87e469a03
  have hBridge5 : q11EdgeS003G005082F03AtanSeries.hi = N3.frac (702512358471552388195650474231621804451779498070219187919887107376379828869298700401918982569772223784334248367082081522978005669051478136207152953317566747) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f24569ae35a53810
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (702512358454386962200913603387921073602371602899332687401619030173465867746576891516783187985483047798687175620247841702838964662881493791725993824246650597 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (702512358454386962200913603387921073602371602899332687401619030173465867746576891516783187985483047798687175620247841702838964662881493791725993824246650597 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G005082F03AtanSeries.lo) = N3.frac (702512358454386962200913603387921073602371602899332687401619030173465867746576891516783187985483047798687175620247841702838964662881493791725993824246650597) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (702512358471552388195650474231621804451779498070219187919887107376379828869298700401918982569772223784334248367082081522978005669051478136207152953317566747 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (702512358471552388195650474231621804451779498070219187919887107376379828869298700401918982569772223784334248367082081522978005669051478136207152953317566747 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G005082F03AtanSeries.hi) = N3.frac (702512358471552388195650474231621804451779498070219187919887107376379828869298700401918982569772223784334248367082081522978005669051478136207152953317566747) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G005082F03AtanShifted.lo = N3.frac (702512358454386962200913603387921073602371602899332687401619030173465867746576891516783187985483047798687175620247841702838964662881493791725993824246650597) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a4eef7c2aa9bb175
  have hBridge17 : q11EdgeS003G005082F03AtanShifted.hi = N3.frac (702512358471552388195650474231621804451779498070219187919887107376379828869298700401918982569772223784334248367082081522978005669051478136207152953317566747) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_eb6f6b1e31a62fe8
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (702512358454386962200913603387921073602371602899332687401619030173465867746576891516783187985483047798687175620247841702838964662881493791725993824246650597 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (702512358454386962200913603387921073602371602899332687401619030173465867746576891516783187985483047798687175620247841702838964662881493791725993824246650597 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G005082F03AtanSeries.lo) = q11EdgeS003G005082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (702512358471552388195650474231621804451779498070219187919887107376379828869298700401918982569772223784334248367082081522978005669051478136207152953317566747 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (702512358471552388195650474231621804451779498070219187919887107376379828869298700401918982569772223784334248367082081522978005669051478136207152953317566747 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G005082F03AtanSeries.hi) = q11EdgeS003G005082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G005082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_ac1440e8c39a90ec : q11EdgeS003G005082F03AtanPositive.lo = N3.frac (552063847617299722331423747433397068413122072291615425227670178809443857736341846750966961488458320352909318712428472124521549036396133498857224944673720584042753167288721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G005082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_916d01c82f28021a : q11EdgeS003G005082F03AtanPositive.hi = N3.frac (552063847617627126851250727909788231773558400002773986761744794429482467571504538231178326550677563551179465837376578233870046866702121584023997435643968557852105993524847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G005082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082F03AtanPositive_exact : atanP q11EdgeS003G005082F03AtanMagnitude = q11EdgeS003G005082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G005082F03AtanMagnitude q11EdgeS003G005082F03AtanReduced q11EdgeS003G005082F03AtanShifted q11EdgeS003G005082F03AtanPositive
    q11EdgeS003G005082F03AtanReduced_exact q11EdgeS003G005082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G005082F03AtanMagnitude = N3.frac (98960503160980927663) (3685208835000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3685208835000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3685208834999999999 rfl
  have hInt7 : (1 : Int) * 3685208835000000000 < (98960503160980927663 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 95275294325980927662 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G005082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G005082F03AtanShifted.lo = N3.frac (702512358454386962200913603387921073602371602899332687401619030173465867746576891516783187985483047798687175620247841702838964662881493791725993824246650597) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a4eef7c2aa9bb175
  have hBridge24 : q11EdgeS003G005082F03AtanShifted.hi = N3.frac (702512358471552388195650474231621804451779498070219187919887107376379828869298700401918982569772223784334248367082081522978005669051478136207152953317566747) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_eb6f6b1e31a62fe8
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (702512358471552388195650474231621804451779498070219187919887107376379828869298700401918982569772223784334248367082081522978005669051478136207152953317566747 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (552063847617299722331423747433397068413122072291615425227670178809443857736341846750966961488458320352909318712428472124521549036396133498857224944673720584042753167288721 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G005082F03AtanShifted.hi) = N3.frac (552063847617299722331423747433397068413122072291615425227670178809443857736341846750966961488458320352909318712428472124521549036396133498857224944673720584042753167288721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (702512358454386962200913603387921073602371602899332687401619030173465867746576891516783187985483047798687175620247841702838964662881493791725993824246650597 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (552063847617627126851250727909788231773558400002773986761744794429482467571504538231178326550677563551179465837376578233870046866702121584023997435643968557852105993524847 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G005082F03AtanShifted.lo) = N3.frac (552063847617627126851250727909788231773558400002773986761744794429482467571504538231178326550677563551179465837376578233870046866702121584023997435643968557852105993524847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G005082F03AtanPositive.lo = N3.frac (552063847617299722331423747433397068413122072291615425227670178809443857736341846750966961488458320352909318712428472124521549036396133498857224944673720584042753167288721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ac1440e8c39a90ec
  have hBridge46 : q11EdgeS003G005082F03AtanPositive.hi = N3.frac (552063847617627126851250727909788231773558400002773986761744794429482467571504538231178326550677563551179465837376578233870046866702121584023997435643968557852105993524847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_916d01c82f28021a
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (552063847617299722331423747433397068413122072291615425227670178809443857736341846750966961488458320352909318712428472124521549036396133498857224944673720584042753167288721 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (552063847617299722331423747433397068413122072291615425227670178809443857736341846750966961488458320352909318712428472124521549036396133498857224944673720584042753167288721 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G005082F03AtanShifted.hi) = q11EdgeS003G005082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (552063847617627126851250727909788231773558400002773986761744794429482467571504538231178326550677563551179465837376578233870046866702121584023997435643968557852105993524847 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (552063847617627126851250727909788231773558400002773986761744794429482467571504538231178326550677563551179465837376578233870046866702121584023997435643968557852105993524847 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G005082F03AtanShifted.lo) = q11EdgeS003G005082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G005082F03AtanValue_exact : atanI q11EdgeS003G005082F03AtanArgument = q11EdgeS003G005082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G005082F03AtanArgument q11EdgeS003G005082F03AtanMagnitude q11EdgeS003G005082F03AtanPositive q11EdgeS003G005082F03AtanValue
    q11EdgeS003G005082F03AtanMagnitude_exact q11EdgeS003G005082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G005082F03AtanArgument = N3.frac (98960503160980927663) (3685208835000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3685208835000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3685208834999999999 rfl
  have hInt7 : (0 : Int) * 3685208835000000000 ≤ (98960503160980927663 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 98960503160980927663 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G005082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G005082F03AtanPositive.lo = N3.frac (552063847617299722331423747433397068413122072291615425227670178809443857736341846750966961488458320352909318712428472124521549036396133498857224944673720584042753167288721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ac1440e8c39a90ec
  have hBridge10 : q11EdgeS003G005082F03AtanPositive.hi = N3.frac (552063847617627126851250727909788231773558400002773986761744794429482467571504538231178326550677563551179465837376578233870046866702121584023997435643968557852105993524847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_916d01c82f28021a
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1686182816526 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (552063847617299722331423747433397068413122072291615425227670178809443857736341846750966961488458320352909318712428472124521549036396133498857224944673720584042753167288721 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 218646501025295897839217664303910171653953812846963745371940115175303420293758392961848216585441626148217844110633262710633642751128670470338951179889745742201263275114496 rfl
  have hInt13 : (552063847617299722331423747433397068413122072291615425227670178809443857736341846750966961488458320352909318712428472124521549036396133498857224944673720584042753167288721 : Int) * 1099511627776 < ((1686182816526 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 141338557404102809520997496569134759526706931694075935883613741455288246842590643475448905750545563204471830417017966289879519653923594007412961723585454257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS003G005082F03AtanPositive.lo) = N3.frac (1686182816526) 1099511627776 := root129_rdn_cert (1686182816526 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1686182816528 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (552063847617627126851250727909788231773558400002773986761744794429482467571504538231178326550677563551179465837376578233870046866702121584023997435643968557852105993524847 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 218646519132080159958822467966542119773019419474964374346553682372605704349894248620206702170280209534226777401119133970261664027855747967542649545901887210190240871350271 rfl
  have hInt17 : (552063847617627126851250727909788231773558400002773986761744794429482467571504538231178326550677563551179465837376578233870046866702121584023997435643968557852105993524847 : Int) * 1099511627776 ≤ (1686182816528 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 141338539297318547401392692906502811407641325066075306909000174257985962786454787817090420165706979818462897126532095030251498377196516510209263357573312789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS003G005082F03AtanPositive.hi) = N3.frac (1686182816528) 1099511627776 := root129_rup_cert (1686182816528 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G005082F03AtanValue.lo = N3.frac (843091408263) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G005082F03AtanValue.hi = N3.frac (105386426033) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1686182816526 : Int) * 549755813888 = (843091408263 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G005082F03AtanPositive.lo) = q11EdgeS003G005082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1686182816528 : Int) * 68719476736 = (105386426033 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G005082F03AtanPositive.hi) = q11EdgeS003G005082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G005082F03 : EV := ⟨⟨((5367513049727 : Rat) / 1099511627776), ((2683756524867 : Rat) / 549755813888)⟩, ⟨((1949129753325 : Rat) / 1099511627776), ((974564876663 : Rat) / 549755813888)⟩, ⟨((843091408263 : Rat) / 549755813888), ((105386426033 : Rat) / 68719476736)⟩⟩
theorem q11EdgeS003G005082F03AtU_exact : edge q11EdgeS003G005082F03U q11EdgeS003G005082Y = q11EdgeS003G005082F03 := by
  refine q11Edge082_exact q11EdgeS003G005082F03U q11EdgeS003G005082Y q11EdgeS003G005082F03LogArgument q11EdgeS003G005082F03AtanArgument q11EdgeS003G005082F03LogValue q11EdgeS003G005082F03AtanValue q11EdgeS003G005082F03
    q11EdgeS003G005082F03LogArgument_exact q11EdgeS003G005082F03AtanArgument_exact q11EdgeS003G005082F03LogValue_exact q11EdgeS003G005082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G005082F03U = N3.frac (296881509482942782989) (50466150063568805000) := rfl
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
  have hInt18 : (0 : Int) * 50466150063568805000 ≤ (296881509482942782989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 296881509482942782989 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G005082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (10093230012713761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10093230012713760 rfl
  have hInt22 : (0 : Int) * 10093230012713761 ≤ (2211125301000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2211125301000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G005082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G005082F03LogValue.lo = N3.frac (1949129753325) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G005082F03LogValue.hi = N3.frac (974564876663) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1949129753325 : Int) * (1099511627776 : Int) = (1949129753325 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082F03LogValue.lo) = N3.frac (1949129753325) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (974564876663 : Int) * (549755813888 : Int) = (974564876663 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082F03LogValue.hi) = N3.frac (974564876663) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G005082F03AtanValue.lo = N3.frac (843091408263) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G005082F03AtanValue.hi = N3.frac (105386426033) (68719476736) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1949129753325 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (849618125549 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082F03LogValue.lo) - (1 : Rat)) = N3.frac (849618125549) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (50466150063568805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (55488118803982422661325127680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (296881509482942782989 : Int) * (849618125549 : Int) * (55488118803982422661325127680000 : Int) = (252235911597055515471531663485961 : Int) * 50466150063568805000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G005082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082F03LogValue.lo) - (1 : Rat))) = N3.frac (252235911597055515471531663485961) (55488118803982422661325127680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (10093230012713761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (86700185631222535408320512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2211125301000000 : Int) * (843091408263 : Int) * (86700185631222535408320512 : Int) = (29127824122906871283796875 : Int) * 10093230012713761 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G005082Y * q11EdgeS003G005082F03AtanValue.lo) = N3.frac (29127824122906871283796875) (86700185631222535408320512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (55488118803982422661325127680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (86700185631222535408320512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (55488118803982422661325127680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((252235911597055515471531663485961 : Int) * 86700185631222535408320512 + (29127824122906871283796875 : Int) * 55488118803982422661325127680000) * (55488118803982422661325127680000 : Int) = (270877719035715913093161663485961 : Int) * 55488118803982422661325127680000 * 86700185631222535408320512 := rfl
  have hBridge57 : ((q11EdgeS003G005082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G005082Y * q11EdgeS003G005082F03AtanValue.lo)) = N3.frac (270877719035715913093161663485961) (55488118803982422661325127680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((974564876663 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (424809062775 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082F03LogValue.hi) - (1 : Rat)) = N3.frac (424809062775) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (50466150063568805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1109762376079648453226502553600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (296881509482942782989 : Int) * (424809062775 : Int) * (1109762376079648453226502553600 : Int) = (5044718231947047939620292125379 : Int) * 50466150063568805000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS003G005082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082F03LogValue.hi) - (1 : Rat))) = N3.frac (5044718231947047939620292125379) (1109762376079648453226502553600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (10093230012713761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (10837523203902816926040064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2211125301000000 : Int) * (105386426033 : Int) * (10837523203902816926040064 : Int) = (3640978015367677514578125 : Int) * 10093230012713761 * 68719476736 := rfl
  have hBridge72 : (q11EdgeS003G005082Y * q11EdgeS003G005082F03AtanValue.hi) = N3.frac (3640978015367677514578125) (10837523203902816926040064) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1109762376079648453226502553600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (10837523203902816926040064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1109762376079648453226502553600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((5044718231947047939620292125379 : Int) * 10837523203902816926040064 + (3640978015367677514578125 : Int) * 1109762376079648453226502553600) * (1109762376079648453226502553600 : Int) = (5417554380720698117113092125379 : Int) * 1109762376079648453226502553600 * 10837523203902816926040064 := rfl
  have hBridge77 : ((q11EdgeS003G005082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G005082Y * q11EdgeS003G005082F03AtanValue.hi)) = N3.frac (5417554380720698117113092125379) (1109762376079648453226502553600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (55488118803982422661325127680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5367513049727 : Int) * 55488118803982422661325127680000 ≤ (270877719035715913093161663485961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32195514777180024994457490292736 rfl
  have hInt80 : (270877719035715913093161663485961 : Int) * 1099511627776 < ((5367513049727 : Int)+1) * 55488118803982422661325127680000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23292604026802397666867637387263 rfl
  have hBridge81 : (rdn ((q11EdgeS003G005082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G005082Y * q11EdgeS003G005082F03AtanValue.lo))) = N3.frac (5367513049727) 1099511627776 := root129_rdn_cert (5367513049727 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1109762376079648453226502553600 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5367513049734 : Int)-1) * 1109762376079648453226502553600 < (5417554380720698117113092125379 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000061069813279361263472738303 rfl
  have hInt84 : (5417554380720698117113092125379 : Int) * 1099511627776 ≤ (5367513049734 : Int) * 1109762376079648453226502553600 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 109701306266369091963029815296 rfl
  have hBridge85 : (rup ((q11EdgeS003G005082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G005082Y * q11EdgeS003G005082F03AtanValue.hi))) = N3.frac (5367513049734) 1099511627776 := root129_rup_cert (5367513049734 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G005082F03.g.lo = N3.frac (5367513049727) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5367513049727 : Int) * 1099511627776 = (5367513049727 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G005082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G005082Y * q11EdgeS003G005082F03AtanValue.lo))) = q11EdgeS003G005082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G005082F03.g.hi = N3.frac (2683756524867) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5367513049734 : Int) * 549755813888 = (2683756524867 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G005082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G005082Y * q11EdgeS003G005082F03AtanValue.hi))) = q11EdgeS003G005082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G005082F03.l.lo = N3.frac (1949129753325) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1949129753325 : Int) * 1099511627776 = (1949129753325 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082F03LogValue.lo) = q11EdgeS003G005082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G005082F03.l.hi = N3.frac (974564876663) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (974564876663 : Int) * 549755813888 = (974564876663 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082F03LogValue.hi) = q11EdgeS003G005082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G005082F03.a.lo = N3.frac (843091408263) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (843091408263 : Int) * 549755813888 = (843091408263 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G005082F03AtanValue.lo = q11EdgeS003G005082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G005082F03.a.hi = N3.frac (105386426033) (68719476736) := rfl
  have hInt112 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (105386426033 : Int) * 68719476736 = (105386426033 : Int) * 68719476736 := rfl
  have hBridge115 : q11EdgeS003G005082F03AtanValue.hi = q11EdgeS003G005082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G005082F03_exact : edge (q11EdgeS003G005082X + frequencyEdge 3) q11EdgeS003G005082Y = q11EdgeS003G005082F03 := by
  rw [q11EdgeS003G005082F03U_exact]
  exact q11EdgeS003G005082F03AtU_exact

end Li2Lean.P0.Q11Data
end
