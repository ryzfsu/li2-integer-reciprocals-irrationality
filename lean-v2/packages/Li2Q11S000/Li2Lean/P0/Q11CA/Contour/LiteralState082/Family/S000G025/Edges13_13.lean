/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G025.Coordinates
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
def q11EdgeS000G025082F04U : Rat := ((34540321665483440330749 : Rat) / 5001913114507205005000)
def q11EdgeS000G025082F04LogArgument : Rat := ((1193083983574000910118645115307564702514901001 : Rat) / 25019134805079167728249128057097050025000000)
def q11EdgeS000G025082F04AtanArgument : Rat := ((34540321665483440330749 : Rat) / 223970576050000000000)
theorem q11EdgeS000G025082F04U_exact : q11EdgeS000G025082X + frequencyEdge 4 = q11EdgeS000G025082F04U := by
  have hBridge1 : q11EdgeS000G025082X = N3.frac (12031712650201017808249) (5001913114507205005000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5001913114507205005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5001913114507205005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031712650201017808249 : Int) * 2 + (9 : Int) * 5001913114507205005000) * (5001913114507205005000 : Int) = (34540321665483440330749 : Int) * 5001913114507205005000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G025082X + frequencyEdge 4) = N3.frac (34540321665483440330749) (5001913114507205005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G025082F04U = N3.frac (34540321665483440330749) (5001913114507205005000) := rfl
  have hInt9 : (5001913114507205005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5001913114507205005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34540321665483440330749 : Int) * 5001913114507205005000 = (34540321665483440330749 : Int) * 5001913114507205005000 := rfl
  have hBridge12 : (q11EdgeS000G025082X + frequencyEdge 4) = q11EdgeS000G025082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G025082F04LogArgument_exact : q11EdgeS000G025082F04U ^ 2 + q11EdgeS000G025082Y ^ 2 = q11EdgeS000G025082F04LogArgument := by
  have hBridge1 : q11EdgeS000G025082F04U = N3.frac (34540321665483440330749) (5001913114507205005000) := rfl
  have hInt2 : (5001913114507205005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5001913114507205005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25019134805079167728249128057097050025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34540321665483440330749 : Int) * (34540321665483440330749 : Int) * (25019134805079167728249128057097050025000000 : Int) = (1193033820755064741285042615307564702514901001 : Int) * 5001913114507205005000 * 5001913114507205005000 := rfl
  have hBridge6 : (q11EdgeS000G025082F04U * q11EdgeS000G025082F04U) = N3.frac (1193033820755064741285042615307564702514901001) (25019134805079167728249128057097050025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082F04U ^ 2) = (q11EdgeS000G025082F04U * q11EdgeS000G025082F04U) := pow_two q11EdgeS000G025082F04U
  have hBridge8 : (q11EdgeS000G025082F04U ^ 2) = N3.frac (1193033820755064741285042615307564702514901001) (25019134805079167728249128057097050025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082Y = N3.frac (44794115210000000) (1000382622901441001) := rfl
  have hInt10 : (1000382622901441001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000382622901441001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000765392203166709129965122283882001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (44794115210000000 : Int) * (44794115210000000 : Int) * (1000765392203166709129965122283882001 : Int) = (2006512757446753344100000000000000 : Int) * 1000382622901441001 * 1000382622901441001 := rfl
  have hBridge14 : (q11EdgeS000G025082Y * q11EdgeS000G025082Y) = N3.frac (2006512757446753344100000000000000) (1000765392203166709129965122283882001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G025082Y ^ 2) = (q11EdgeS000G025082Y * q11EdgeS000G025082Y) := pow_two q11EdgeS000G025082Y
  have hBridge16 : (q11EdgeS000G025082Y ^ 2) = N3.frac (2006512757446753344100000000000000) (1000765392203166709129965122283882001) := hBridge15.trans hBridge14
  have hInt17 : (25019134805079167728249128057097050025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1000765392203166709129965122283882001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25019134805079167728249128057097050025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1193033820755064741285042615307564702514901001 : Int) * 1000765392203166709129965122283882001 + (2006512757446753344100000000000000 : Int) * 25019134805079167728249128057097050025000000) * (25019134805079167728249128057097050025000000 : Int) = (1193083983574000910118645115307564702514901001 : Int) * 25019134805079167728249128057097050025000000 * 1000765392203166709129965122283882001 := rfl
  have hBridge21 : ((q11EdgeS000G025082F04U ^ 2) + (q11EdgeS000G025082Y ^ 2)) = N3.frac (1193083983574000910118645115307564702514901001) (25019134805079167728249128057097050025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G025082F04LogArgument = N3.frac (1193083983574000910118645115307564702514901001) (25019134805079167728249128057097050025000000) := rfl
  have hInt23 : (25019134805079167728249128057097050025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25019134805079167728249128057097050025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1193083983574000910118645115307564702514901001 : Int) * 25019134805079167728249128057097050025000000 = (1193083983574000910118645115307564702514901001 : Int) * 25019134805079167728249128057097050025000000 := rfl
  have hBridge26 : ((q11EdgeS000G025082F04U ^ 2) + (q11EdgeS000G025082Y ^ 2)) = q11EdgeS000G025082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G025082F04AtanArgument_exact : q11EdgeS000G025082F04U / q11EdgeS000G025082Y = q11EdgeS000G025082F04AtanArgument := by
  have hBridge1 : q11EdgeS000G025082F04U = N3.frac (34540321665483440330749) (5001913114507205005000) := rfl
  have hBridge2 : q11EdgeS000G025082Y = N3.frac (44794115210000000) (1000382622901441001) := rfl
  have hInt3 : (5001913114507205005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000382622901441001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (223970576050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (44794115210000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34540321665483440330749 : Int) * 1000382622901441001 * (223970576050000000000 : Int) = (34540321665483440330749 : Int) * 5001913114507205005000 * (44794115210000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G025082F04U / q11EdgeS000G025082Y) = N3.frac (34540321665483440330749) (223970576050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G025082F04AtanArgument = N3.frac (34540321665483440330749) (223970576050000000000) := rfl
  have hInt10 : (223970576050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (223970576050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (34540321665483440330749 : Int) * 223970576050000000000 = (34540321665483440330749 : Int) * 223970576050000000000 := rfl
  have hBridge13 : (q11EdgeS000G025082F04U / q11EdgeS000G025082Y) = q11EdgeS000G025082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G025082F04LogK : Int := 6
def q11EdgeS000G025082F04LogDown : Rat := ((819254019893 : Rat) / 1099511627776)
def q11EdgeS000G025082F04LogUp : Rat := ((409627009947 : Rat) / 549755813888)
def q11EdgeS000G025082F04LogY : Rat := ((-280257607883 : Rat) / 1918765647669)
theorem q11EdgeS000G025082F04LogK_exact : logRed q11EdgeS000G025082F04LogArgument = q11EdgeS000G025082F04LogK := by
  have hBridge1 : q11EdgeS000G025082F04LogArgument = N3.frac (1193083983574000910118645115307564702514901001) (25019134805079167728249128057097050025000000) := rfl
  have hInt2 : (25019134805079167728249128057097050025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-2649501632017741604931247140246355038900999 : Int) * 1193083983574000910118645115307564702514901001 + (126346413904441219955046537675251180175806653 : Int) * 25019134805079167728249128057097050025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G025082F04LogArgument.num = (1193083983574000910118645115307564702514901001 : Int) ∧ q11EdgeS000G025082F04LogArgument.den = (25019134805079167728249128057097050025000000 : Nat) := N3.canonical hInt2 (-2649501632017741604931247140246355038900999) (126346413904441219955046537675251180175806653) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 1193083983574000910118645115307564702514901001 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1193083983574000910118645115307564702514901001 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1193083983574000910118645115307564702514901001 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25019134805079167728249128057097050025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25019134805079167728249128057097050025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25019134805079167728249128057097050025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (25019134805079167728249128057097050025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (800612313762533367303972097827105600800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1193083983574000910118645115307564702514901001 : Int) * 1 * (800612313762533367303972097827105600800000000 : Int) = (1193083983574000910118645115307564702514901001 : Int) * 25019134805079167728249128057097050025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS000G025082F04LogArgument / pow2z (5 : Int)) = N3.frac (1193083983574000910118645115307564702514901001) (800612313762533367303972097827105600800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (800612313762533367303972097827105600800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 800612313762533367303972097827105600799999999 rfl
  have hInt41 : (4 : Int) * 800612313762533367303972097827105600800000000 < (1193083983574000910118645115307564702514901001 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 376802695671869261140046954614271704344703002 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G025082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS000G025082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G025082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1193083983574000910118645115307564702514901001 : Int) - (Nat.log2 25019134805079167728249128057097050025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G025082F04LogArgument (5) he hBridge42
theorem q11EdgeS000G025082F04LogDown_exact : rdn (q11EdgeS000G025082F04LogArgument / pow2z q11EdgeS000G025082F04LogK) = q11EdgeS000G025082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G025082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS000G025082F04LogK]
  have hBridge8 : pow2z q11EdgeS000G025082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082F04LogArgument = N3.frac (1193083983574000910118645115307564702514901001) (25019134805079167728249128057097050025000000) := rfl
  have hInt10 : (25019134805079167728249128057097050025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1601224627525066734607944195654211201600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1193083983574000910118645115307564702514901001 : Int) * 1 * (1601224627525066734607944195654211201600000000 : Int) = (1193083983574000910118645115307564702514901001 : Int) * 25019134805079167728249128057097050025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS000G025082F04LogArgument / pow2z q11EdgeS000G025082F04LogK) = N3.frac (1193083983574000910118645115307564702514901001) (1601224627525066734607944195654211201600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1601224627525066734607944195654211201600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (819254019893 : Int) * 1601224627525066734607944195654211201600000000 ≤ (1193083983574000910118645115307564702514901001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1341648886807694397162653043770167076201803776 rfl
  have hInt18 : (1193083983574000910118645115307564702514901001 : Int) * 1099511627776 < ((819254019893 : Int)+1) * 1601224627525066734607944195654211201600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259575740717372337445291151884044125398196223 rfl
  have hBridge19 : (rdn (q11EdgeS000G025082F04LogArgument / pow2z q11EdgeS000G025082F04LogK)) = N3.frac (819254019893) 1099511627776 := root129_rdn_cert (819254019893 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G025082F04LogDown = N3.frac (819254019893) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (819254019893 : Int) * 1099511627776 = (819254019893 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G025082F04LogArgument / pow2z q11EdgeS000G025082F04LogK)) = q11EdgeS000G025082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G025082F04LogUp_exact : rup (q11EdgeS000G025082F04LogArgument / pow2z q11EdgeS000G025082F04LogK) = q11EdgeS000G025082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G025082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS000G025082F04LogK]
  have hBridge8 : pow2z q11EdgeS000G025082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082F04LogArgument = N3.frac (1193083983574000910118645115307564702514901001) (25019134805079167728249128057097050025000000) := rfl
  have hInt10 : (25019134805079167728249128057097050025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1601224627525066734607944195654211201600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1193083983574000910118645115307564702514901001 : Int) * 1 * (1601224627525066734607944195654211201600000000 : Int) = (1193083983574000910118645115307564702514901001 : Int) * 25019134805079167728249128057097050025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS000G025082F04LogArgument / pow2z q11EdgeS000G025082F04LogK) = N3.frac (1193083983574000910118645115307564702514901001) (1601224627525066734607944195654211201600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1601224627525066734607944195654211201600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((819254019894 : Int)-1) * 1601224627525066734607944195654211201600000000 < (1193083983574000910118645115307564702514901001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1341648886807694397162653043770167076201803775 rfl
  have hInt18 : (1193083983574000910118645115307564702514901001 : Int) * 1099511627776 ≤ (819254019894 : Int) * 1601224627525066734607944195654211201600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 259575740717372337445291151884044125398196224 rfl
  have hBridge19 : (rup (q11EdgeS000G025082F04LogArgument / pow2z q11EdgeS000G025082F04LogK)) = N3.frac (819254019894) 1099511627776 := root129_rup_cert (819254019894 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G025082F04LogUp = N3.frac (409627009947) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (819254019894 : Int) * 549755813888 = (409627009947 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G025082F04LogArgument / pow2z q11EdgeS000G025082F04LogK)) = q11EdgeS000G025082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G025082F04LogY_exact : logCoordinate q11EdgeS000G025082F04LogDown = q11EdgeS000G025082F04LogY := by
  have hBridge1 : q11EdgeS000G025082F04LogDown = N3.frac (819254019893) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((819254019893 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-280257607883 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G025082F04LogDown - (1 : Rat)) = N3.frac (-280257607883) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((819254019893 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1918765647669 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G025082F04LogDown + (1 : Rat)) = N3.frac (1918765647669) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1918765647669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1918765647669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-280257607883 : Int) * 1099511627776 * (1918765647669 : Int) = (-280257607883 : Int) * 1099511627776 * (1918765647669 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G025082F04LogDown - (1 : Rat)) / (q11EdgeS000G025082F04LogDown + (1 : Rat))) = N3.frac (-280257607883) (1918765647669) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G025082F04LogDown = ((q11EdgeS000G025082F04LogDown - (1 : Rat)) / (q11EdgeS000G025082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G025082F04LogDown = N3.frac (-280257607883) (1918765647669) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G025082F04LogY = N3.frac (-280257607883) (1918765647669) := rfl
  have hInt23 : (1918765647669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1918765647669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-280257607883 : Int) * 1918765647669 = (-280257607883 : Int) * 1918765647669 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G025082F04LogDown = q11EdgeS000G025082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G025082F04LogH0 : Rat := ((7948468707147882822861395964156904803803503590670578713283914560680932946242413762353176622755879335810332688127101210385324 : Rat) / 7891619458902757855934674805704222431333606630056867406022103792422177182836911450989460377802127669003414450817763061244345)
def q11EdgeS000G025082F04LogH1 : Rat := ((723785543506341221522710920417317029250118892152605756166570729642674850009497205235170450967521611 : Rat) / 2143493969142013955576731596294804081826076135961624911459247981772489107626677541783096209143998145)
def q11EdgeS000G025082F04LogH2 : Rat := ((118246016912055787620207231504438708239973425867540640514299888281571047264 : Rat) / 582208305871227167032211422131216610243611000963418534806366470886176103945)
def q11EdgeS000G025082F04LogH3 : Rat := ((4594490300869876515331422628621134332663516031655 : Rat) / 31627475169535846346571636662256912317422099928349)
def q11EdgeS000G025082F04LogH4 : Rat := ((138737968546827339899476 : Rat) / 1227220536891545681711187)
def q11EdgeS000G025082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G025082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G025082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G025082F04LogP1 : Rat := ((78544326776301383741689 : Rat) / 3681661610674637045133561)
def q11EdgeS000G025082F04LogP2 : Rat := ((6169211268742414520360479612489082461876572721 : Rat) / 13554632215515362719959272855252962421752328540721)
def q11EdgeS000G025082F04LogP3 : Rat := ((484556545844145060633884347817110829236738650424174306679146487865769 : Rat) / 49903569074676614317046693325532852306595228654007302983402840361672237481)
def q11EdgeS000G025082F04LogP4 : Rat := ((38059167678378391873620551814545923098661947584598547584238362947226977713032672497201343841 : Rat) / 183728054497886910478005565396697492727949383082424992410792684151927637796572360724265389355199841)
def q11EdgeS000G025082F04LogP5 : Rat := ((2989331702964600095459514247037973207041147248161287417103773672542178850281598666774687095050552851003599615087449 : Rat) / 676424525048807816222972126203219065542880568290588634801894610779043758528878124370525175240182371628864095784379690963801)
def q11EdgeS000G025082F04LogP6 : Rat := ((234795046120409053831721902408259312638159281387918316080089865466024603984586436205407465496297984450903685330539925443037119556561961361 : Rat) / 2490366206391020156090851799042079489110960357103781910044901433245891247556055742153643701643651047515937622743756253908783630746499444512861225361)
theorem q11EdgeS000G025082F04LogH6_exact : hsum (q11EdgeS000G025082F04LogY ^ 2) 6 0 = q11EdgeS000G025082F04LogH6 := by
  have hBridge1 : q11EdgeS000G025082F04LogY = N3.frac (-280257607883) (1918765647669) := rfl
  have hInt2 : (1918765647669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918765647669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3681661610674637045133561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280257607883 : Int) * (-280257607883 : Int) * (3681661610674637045133561 : Int) = (78544326776301383741689 : Int) * 1918765647669 * 1918765647669 := rfl
  have hBridge6 : (q11EdgeS000G025082F04LogY * q11EdgeS000G025082F04LogY) = N3.frac (78544326776301383741689) (3681661610674637045133561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082F04LogY ^ 2) = (q11EdgeS000G025082F04LogY * q11EdgeS000G025082F04LogY) := pow_two q11EdgeS000G025082F04LogY
  have hBridge8 : (q11EdgeS000G025082F04LogY ^ 2) = N3.frac (78544326776301383741689) (3681661610674637045133561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G025082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G025082F04LogH5_exact : hsum (q11EdgeS000G025082F04LogY ^ 2) 5 1 = q11EdgeS000G025082F04LogH5 := by
  have hBridge1 : q11EdgeS000G025082F04LogY = N3.frac (-280257607883) (1918765647669) := rfl
  have hInt2 : (1918765647669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918765647669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3681661610674637045133561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280257607883 : Int) * (-280257607883 : Int) * (3681661610674637045133561 : Int) = (78544326776301383741689 : Int) * 1918765647669 * 1918765647669 := rfl
  have hBridge6 : (q11EdgeS000G025082F04LogY * q11EdgeS000G025082F04LogY) = N3.frac (78544326776301383741689) (3681661610674637045133561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082F04LogY ^ 2) = (q11EdgeS000G025082F04LogY * q11EdgeS000G025082F04LogY) := pow_two q11EdgeS000G025082F04LogY
  have hBridge8 : (q11EdgeS000G025082F04LogY ^ 2) = N3.frac (78544326776301383741689) (3681661610674637045133561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G025082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3681661610674637045133561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78544326776301383741689 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3681661610674637045133561 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G025082F04LogY ^ 2) * q11EdgeS000G025082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G025082F04LogY ^ 2) * q11EdgeS000G025082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G025082F04LogY ^ 2) * q11EdgeS000G025082F04LogH6)) = q11EdgeS000G025082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G025082F04LogY ^ 2) 5 0 q11EdgeS000G025082F04LogH6 q11EdgeS000G025082F04LogH5 q11EdgeS000G025082F04LogH6_exact hBridge32
theorem q11EdgeS000G025082F04LogH4_exact : hsum (q11EdgeS000G025082F04LogY ^ 2) 4 2 = q11EdgeS000G025082F04LogH4 := by
  have hBridge1 : q11EdgeS000G025082F04LogY = N3.frac (-280257607883) (1918765647669) := rfl
  have hInt2 : (1918765647669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918765647669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3681661610674637045133561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280257607883 : Int) * (-280257607883 : Int) * (3681661610674637045133561 : Int) = (78544326776301383741689 : Int) * 1918765647669 * 1918765647669 := rfl
  have hBridge6 : (q11EdgeS000G025082F04LogY * q11EdgeS000G025082F04LogY) = N3.frac (78544326776301383741689) (3681661610674637045133561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082F04LogY ^ 2) = (q11EdgeS000G025082F04LogY * q11EdgeS000G025082F04LogY) := pow_two q11EdgeS000G025082F04LogY
  have hBridge8 : (q11EdgeS000G025082F04LogY ^ 2) = N3.frac (78544326776301383741689) (3681661610674637045133561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082F04LogH4 = N3.frac (138737968546827339899476) (1227220536891545681711187) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G025082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3681661610674637045133561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3681661610674637045133561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78544326776301383741689 : Int) * (1 : Int) * (3681661610674637045133561 : Int) = (7140393343300125794699 : Int) * 3681661610674637045133561 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G025082F04LogY ^ 2) * q11EdgeS000G025082F04LogH5) = N3.frac (7140393343300125794699) (3681661610674637045133561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3681661610674637045133561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1227220536891545681711187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3681661610674637045133561 + (7140393343300125794699 : Int) * 9) * (1227220536891545681711187 : Int) = (138737968546827339899476 : Int) * 9 * 3681661610674637045133561 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G025082F04LogY ^ 2) * q11EdgeS000G025082F04LogH5)) = N3.frac (138737968546827339899476) (1227220536891545681711187) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1227220536891545681711187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1227220536891545681711187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (138737968546827339899476 : Int) * 1227220536891545681711187 = (138737968546827339899476 : Int) * 1227220536891545681711187 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G025082F04LogY ^ 2) * q11EdgeS000G025082F04LogH5)) = q11EdgeS000G025082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G025082F04LogY ^ 2) 4 1 q11EdgeS000G025082F04LogH5 q11EdgeS000G025082F04LogH4 q11EdgeS000G025082F04LogH5_exact hBridge32
theorem q11EdgeS000G025082F04LogH3_exact : hsum (q11EdgeS000G025082F04LogY ^ 2) 3 3 = q11EdgeS000G025082F04LogH3 := by
  have hBridge1 : q11EdgeS000G025082F04LogY = N3.frac (-280257607883) (1918765647669) := rfl
  have hInt2 : (1918765647669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918765647669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3681661610674637045133561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280257607883 : Int) * (-280257607883 : Int) * (3681661610674637045133561 : Int) = (78544326776301383741689 : Int) * 1918765647669 * 1918765647669 := rfl
  have hBridge6 : (q11EdgeS000G025082F04LogY * q11EdgeS000G025082F04LogY) = N3.frac (78544326776301383741689) (3681661610674637045133561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082F04LogY ^ 2) = (q11EdgeS000G025082F04LogY * q11EdgeS000G025082F04LogY) := pow_two q11EdgeS000G025082F04LogY
  have hBridge8 : (q11EdgeS000G025082F04LogY ^ 2) = N3.frac (78544326776301383741689) (3681661610674637045133561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082F04LogH3 = N3.frac (4594490300869876515331422628621134332663516031655) (31627475169535846346571636662256912317422099928349) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G025082F04LogH4 = N3.frac (138737968546827339899476) (1227220536891545681711187) := rfl
  have hInt19 : (3681661610674637045133561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1227220536891545681711187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4518210738505120906653090951750987473917442846907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78544326776301383741689 : Int) * (138737968546827339899476 : Int) * (4518210738505120906653090951750987473917442846907 : Int) = (10897080337822229811190239552878122678010454964 : Int) * 3681661610674637045133561 * 1227220536891545681711187 := rfl
  have hBridge23 : ((q11EdgeS000G025082F04LogY ^ 2) * q11EdgeS000G025082F04LogH4) = N3.frac (10897080337822229811190239552878122678010454964) (4518210738505120906653090951750987473917442846907) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4518210738505120906653090951750987473917442846907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (31627475169535846346571636662256912317422099928349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4518210738505120906653090951750987473917442846907 + (10897080337822229811190239552878122678010454964 : Int) * 7) * (31627475169535846346571636662256912317422099928349 : Int) = (4594490300869876515331422628621134332663516031655 : Int) * 7 * 4518210738505120906653090951750987473917442846907 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G025082F04LogY ^ 2) * q11EdgeS000G025082F04LogH4)) = N3.frac (4594490300869876515331422628621134332663516031655) (31627475169535846346571636662256912317422099928349) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (31627475169535846346571636662256912317422099928349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (31627475169535846346571636662256912317422099928349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4594490300869876515331422628621134332663516031655 : Int) * 31627475169535846346571636662256912317422099928349 = (4594490300869876515331422628621134332663516031655 : Int) * 31627475169535846346571636662256912317422099928349 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G025082F04LogY ^ 2) * q11EdgeS000G025082F04LogH4)) = q11EdgeS000G025082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G025082F04LogY ^ 2) 3 2 q11EdgeS000G025082F04LogH4 q11EdgeS000G025082F04LogH3 q11EdgeS000G025082F04LogH4_exact hBridge32
theorem q11EdgeS000G025082F04LogH2_exact : hsum (q11EdgeS000G025082F04LogY ^ 2) 2 4 = q11EdgeS000G025082F04LogH2 := by
  have hBridge1 : q11EdgeS000G025082F04LogY = N3.frac (-280257607883) (1918765647669) := rfl
  have hInt2 : (1918765647669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918765647669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3681661610674637045133561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280257607883 : Int) * (-280257607883 : Int) * (3681661610674637045133561 : Int) = (78544326776301383741689 : Int) * 1918765647669 * 1918765647669 := rfl
  have hBridge6 : (q11EdgeS000G025082F04LogY * q11EdgeS000G025082F04LogY) = N3.frac (78544326776301383741689) (3681661610674637045133561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082F04LogY ^ 2) = (q11EdgeS000G025082F04LogY * q11EdgeS000G025082F04LogY) := pow_two q11EdgeS000G025082F04LogY
  have hBridge8 : (q11EdgeS000G025082F04LogY ^ 2) = N3.frac (78544326776301383741689) (3681661610674637045133561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082F04LogH2 = N3.frac (118246016912055787620207231504438708239973425867540640514299888281571047264) (582208305871227167032211422131216610243611000963418534806366470886176103945) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G025082F04LogH3 = N3.frac (4594490300869876515331422628621134332663516031655) (31627475169535846346571636662256912317422099928349) := rfl
  have hInt19 : (3681661610674637045133561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (31627475169535846346571636662256912317422099928349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (116441661174245433406442284426243322048722200192683706961273294177235220789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78544326776301383741689 : Int) * (4594490300869876515331422628621134332663516031655 : Int) * (116441661174245433406442284426243322048722200192683706961273294177235220789 : Int) = (360871147562070842752989415639077238250245134971386710605318820867165295 : Int) * 3681661610674637045133561 * 31627475169535846346571636662256912317422099928349 := rfl
  have hBridge23 : ((q11EdgeS000G025082F04LogY ^ 2) * q11EdgeS000G025082F04LogH3) = N3.frac (360871147562070842752989415639077238250245134971386710605318820867165295) (116441661174245433406442284426243322048722200192683706961273294177235220789) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (116441661174245433406442284426243322048722200192683706961273294177235220789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (582208305871227167032211422131216610243611000963418534806366470886176103945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 116441661174245433406442284426243322048722200192683706961273294177235220789 + (360871147562070842752989415639077238250245134971386710605318820867165295 : Int) * 5) * (582208305871227167032211422131216610243611000963418534806366470886176103945 : Int) = (118246016912055787620207231504438708239973425867540640514299888281571047264 : Int) * 5 * 116441661174245433406442284426243322048722200192683706961273294177235220789 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G025082F04LogY ^ 2) * q11EdgeS000G025082F04LogH3)) = N3.frac (118246016912055787620207231504438708239973425867540640514299888281571047264) (582208305871227167032211422131216610243611000963418534806366470886176103945) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (582208305871227167032211422131216610243611000963418534806366470886176103945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (582208305871227167032211422131216610243611000963418534806366470886176103945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (118246016912055787620207231504438708239973425867540640514299888281571047264 : Int) * 582208305871227167032211422131216610243611000963418534806366470886176103945 = (118246016912055787620207231504438708239973425867540640514299888281571047264 : Int) * 582208305871227167032211422131216610243611000963418534806366470886176103945 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G025082F04LogY ^ 2) * q11EdgeS000G025082F04LogH3)) = q11EdgeS000G025082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G025082F04LogY ^ 2) 2 3 q11EdgeS000G025082F04LogH3 q11EdgeS000G025082F04LogH2 q11EdgeS000G025082F04LogH3_exact hBridge32
theorem q11EdgeS000G025082F04LogH1_exact : hsum (q11EdgeS000G025082F04LogY ^ 2) 1 5 = q11EdgeS000G025082F04LogH1 := by
  have hBridge1 : q11EdgeS000G025082F04LogY = N3.frac (-280257607883) (1918765647669) := rfl
  have hInt2 : (1918765647669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918765647669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3681661610674637045133561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280257607883 : Int) * (-280257607883 : Int) * (3681661610674637045133561 : Int) = (78544326776301383741689 : Int) * 1918765647669 * 1918765647669 := rfl
  have hBridge6 : (q11EdgeS000G025082F04LogY * q11EdgeS000G025082F04LogY) = N3.frac (78544326776301383741689) (3681661610674637045133561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082F04LogY ^ 2) = (q11EdgeS000G025082F04LogY * q11EdgeS000G025082F04LogY) := pow_two q11EdgeS000G025082F04LogY
  have hBridge8 : (q11EdgeS000G025082F04LogY ^ 2) = N3.frac (78544326776301383741689) (3681661610674637045133561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082F04LogH1 = N3.frac (723785543506341221522710920417317029250118892152605756166570729642674850009497205235170450967521611) (2143493969142013955576731596294804081826076135961624911459247981772489107626677541783096209143998145) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G025082F04LogH2 = N3.frac (118246016912055787620207231504438708239973425867540640514299888281571047264) (582208305871227167032211422131216610243611000963418534806366470886176103945) := rfl
  have hInt19 : (3681661610674637045133561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (582208305871227167032211422131216610243611000963418534806366470886176103945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2143493969142013955576731596294804081826076135961624911459247981772489107626677541783096209143998145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78544326776301383741689 : Int) * (118246016912055787620207231504438708239973425867540640514299888281571047264 : Int) * (2143493969142013955576731596294804081826076135961624911459247981772489107626677541783096209143998145 : Int) = (9287553792336569663800388319049001974760180165397452346821402385178480800604691307471714586188896 : Int) * 3681661610674637045133561 * 582208305871227167032211422131216610243611000963418534806366470886176103945 := rfl
  have hBridge23 : ((q11EdgeS000G025082F04LogY ^ 2) * q11EdgeS000G025082F04LogH2) = N3.frac (9287553792336569663800388319049001974760180165397452346821402385178480800604691307471714586188896) (2143493969142013955576731596294804081826076135961624911459247981772489107626677541783096209143998145) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2143493969142013955576731596294804081826076135961624911459247981772489107626677541783096209143998145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2143493969142013955576731596294804081826076135961624911459247981772489107626677541783096209143998145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2143493969142013955576731596294804081826076135961624911459247981772489107626677541783096209143998145 + (9287553792336569663800388319049001974760180165397452346821402385178480800604691307471714586188896 : Int) * 3) * (2143493969142013955576731596294804081826076135961624911459247981772489107626677541783096209143998145 : Int) = (723785543506341221522710920417317029250118892152605756166570729642674850009497205235170450967521611 : Int) * 3 * 2143493969142013955576731596294804081826076135961624911459247981772489107626677541783096209143998145 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G025082F04LogY ^ 2) * q11EdgeS000G025082F04LogH2)) = N3.frac (723785543506341221522710920417317029250118892152605756166570729642674850009497205235170450967521611) (2143493969142013955576731596294804081826076135961624911459247981772489107626677541783096209143998145) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2143493969142013955576731596294804081826076135961624911459247981772489107626677541783096209143998145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2143493969142013955576731596294804081826076135961624911459247981772489107626677541783096209143998145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (723785543506341221522710920417317029250118892152605756166570729642674850009497205235170450967521611 : Int) * 2143493969142013955576731596294804081826076135961624911459247981772489107626677541783096209143998145 = (723785543506341221522710920417317029250118892152605756166570729642674850009497205235170450967521611 : Int) * 2143493969142013955576731596294804081826076135961624911459247981772489107626677541783096209143998145 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G025082F04LogY ^ 2) * q11EdgeS000G025082F04LogH2)) = q11EdgeS000G025082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G025082F04LogY ^ 2) 1 4 q11EdgeS000G025082F04LogH2 q11EdgeS000G025082F04LogH1 q11EdgeS000G025082F04LogH2_exact hBridge32
theorem q11EdgeS000G025082F04LogH0_exact : hsum (q11EdgeS000G025082F04LogY ^ 2) 0 6 = q11EdgeS000G025082F04LogH0 := by
  have hBridge1 : q11EdgeS000G025082F04LogY = N3.frac (-280257607883) (1918765647669) := rfl
  have hInt2 : (1918765647669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918765647669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3681661610674637045133561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280257607883 : Int) * (-280257607883 : Int) * (3681661610674637045133561 : Int) = (78544326776301383741689 : Int) * 1918765647669 * 1918765647669 := rfl
  have hBridge6 : (q11EdgeS000G025082F04LogY * q11EdgeS000G025082F04LogY) = N3.frac (78544326776301383741689) (3681661610674637045133561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082F04LogY ^ 2) = (q11EdgeS000G025082F04LogY * q11EdgeS000G025082F04LogY) := pow_two q11EdgeS000G025082F04LogY
  have hBridge8 : (q11EdgeS000G025082F04LogY ^ 2) = N3.frac (78544326776301383741689) (3681661610674637045133561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082F04LogH0 = N3.frac (7948468707147882822861395964156904803803503590670578713283914560680932946242413762353176622755879335810332688127101210385324) (7891619458902757855934674805704222431333606630056867406022103792422177182836911450989460377802127669003414450817763061244345) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G025082F04LogH1 = N3.frac (723785543506341221522710920417317029250118892152605756166570729642674850009497205235170450967521611) (2143493969142013955576731596294804081826076135961624911459247981772489107626677541783096209143998145) := rfl
  have hInt19 : (3681661610674637045133561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2143493969142013955576731596294804081826076135961624911459247981772489107626677541783096209143998145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7891619458902757855934674805704222431333606630056867406022103792422177182836911450989460377802127669003414450817763061244345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78544326776301383741689 : Int) * (723785543506341221522710920417317029250118892152605756166570729642674850009497205235170450967521611 : Int) * (7891619458902757855934674805704222431333606630056867406022103792422177182836911450989460377802127669003414450817763061244345 : Int) = (56849248245124966926721158452682372469896960613711307261810768258755763405502311363716244953751666806918237309338149140979 : Int) * 3681661610674637045133561 * 2143493969142013955576731596294804081826076135961624911459247981772489107626677541783096209143998145 := rfl
  have hBridge23 : ((q11EdgeS000G025082F04LogY ^ 2) * q11EdgeS000G025082F04LogH1) = N3.frac (56849248245124966926721158452682372469896960613711307261810768258755763405502311363716244953751666806918237309338149140979) (7891619458902757855934674805704222431333606630056867406022103792422177182836911450989460377802127669003414450817763061244345) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7891619458902757855934674805704222431333606630056867406022103792422177182836911450989460377802127669003414450817763061244345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7891619458902757855934674805704222431333606630056867406022103792422177182836911450989460377802127669003414450817763061244345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7891619458902757855934674805704222431333606630056867406022103792422177182836911450989460377802127669003414450817763061244345 + (56849248245124966926721158452682372469896960613711307261810768258755763405502311363716244953751666806918237309338149140979 : Int) * 1) * (7891619458902757855934674805704222431333606630056867406022103792422177182836911450989460377802127669003414450817763061244345 : Int) = (7948468707147882822861395964156904803803503590670578713283914560680932946242413762353176622755879335810332688127101210385324 : Int) * 1 * 7891619458902757855934674805704222431333606630056867406022103792422177182836911450989460377802127669003414450817763061244345 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G025082F04LogY ^ 2) * q11EdgeS000G025082F04LogH1)) = N3.frac (7948468707147882822861395964156904803803503590670578713283914560680932946242413762353176622755879335810332688127101210385324) (7891619458902757855934674805704222431333606630056867406022103792422177182836911450989460377802127669003414450817763061244345) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7891619458902757855934674805704222431333606630056867406022103792422177182836911450989460377802127669003414450817763061244345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7891619458902757855934674805704222431333606630056867406022103792422177182836911450989460377802127669003414450817763061244345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7948468707147882822861395964156904803803503590670578713283914560680932946242413762353176622755879335810332688127101210385324 : Int) * 7891619458902757855934674805704222431333606630056867406022103792422177182836911450989460377802127669003414450817763061244345 = (7948468707147882822861395964156904803803503590670578713283914560680932946242413762353176622755879335810332688127101210385324 : Int) * 7891619458902757855934674805704222431333606630056867406022103792422177182836911450989460377802127669003414450817763061244345 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G025082F04LogY ^ 2) * q11EdgeS000G025082F04LogH1)) = q11EdgeS000G025082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G025082F04LogY ^ 2) 0 5 q11EdgeS000G025082F04LogH1 q11EdgeS000G025082F04LogH0 q11EdgeS000G025082F04LogH1_exact hBridge32
theorem q11EdgeS000G025082F04LogP0_exact : (q11EdgeS000G025082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G025082F04LogP0 := by
  have hBridge1 : q11EdgeS000G025082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G025082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G025082F04LogP1_exact : (q11EdgeS000G025082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G025082F04LogP1 := by
  have hBridge1 : q11EdgeS000G025082F04LogP1 = N3.frac (78544326776301383741689) (3681661610674637045133561) := rfl
  have hBridge2 : q11EdgeS000G025082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G025082F04LogY = N3.frac (-280257607883) (1918765647669) := rfl
  have hInt4 : (1918765647669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918765647669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3681661610674637045133561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280257607883 : Int) * (-280257607883 : Int) * (3681661610674637045133561 : Int) = (78544326776301383741689 : Int) * 1918765647669 * 1918765647669 := rfl
  have hBridge8 : (q11EdgeS000G025082F04LogY * q11EdgeS000G025082F04LogY) = N3.frac (78544326776301383741689) (3681661610674637045133561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082F04LogY ^ 2) = (q11EdgeS000G025082F04LogY * q11EdgeS000G025082F04LogY) := pow_two q11EdgeS000G025082F04LogY
  have hBridge10 : (q11EdgeS000G025082F04LogY ^ 2) = N3.frac (78544326776301383741689) (3681661610674637045133561) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3681661610674637045133561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3681661610674637045133561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (78544326776301383741689 : Int) * (3681661610674637045133561 : Int) = (78544326776301383741689 : Int) * 1 * 3681661610674637045133561 := rfl
  have hBridge15 : (q11EdgeS000G025082F04LogP0 * (q11EdgeS000G025082F04LogY ^ 2)) = N3.frac (78544326776301383741689) (3681661610674637045133561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3681661610674637045133561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3681661610674637045133561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (78544326776301383741689 : Int) * 3681661610674637045133561 = (78544326776301383741689 : Int) * 3681661610674637045133561 := rfl
  have hBridge19 : (q11EdgeS000G025082F04LogP0 * (q11EdgeS000G025082F04LogY ^ 2)) = q11EdgeS000G025082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082F04LogY ^ 2) 0 q11EdgeS000G025082F04LogP0 q11EdgeS000G025082F04LogP1 q11EdgeS000G025082F04LogP0_exact hBridge19
theorem q11EdgeS000G025082F04LogP2_exact : (q11EdgeS000G025082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G025082F04LogP2 := by
  have hBridge1 : q11EdgeS000G025082F04LogP2 = N3.frac (6169211268742414520360479612489082461876572721) (13554632215515362719959272855252962421752328540721) := rfl
  have hBridge2 : q11EdgeS000G025082F04LogP1 = N3.frac (78544326776301383741689) (3681661610674637045133561) := rfl
  have hBridge3 : q11EdgeS000G025082F04LogY = N3.frac (-280257607883) (1918765647669) := rfl
  have hInt4 : (1918765647669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918765647669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3681661610674637045133561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280257607883 : Int) * (-280257607883 : Int) * (3681661610674637045133561 : Int) = (78544326776301383741689 : Int) * 1918765647669 * 1918765647669 := rfl
  have hBridge8 : (q11EdgeS000G025082F04LogY * q11EdgeS000G025082F04LogY) = N3.frac (78544326776301383741689) (3681661610674637045133561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082F04LogY ^ 2) = (q11EdgeS000G025082F04LogY * q11EdgeS000G025082F04LogY) := pow_two q11EdgeS000G025082F04LogY
  have hBridge10 : (q11EdgeS000G025082F04LogY ^ 2) = N3.frac (78544326776301383741689) (3681661610674637045133561) := hBridge9.trans hBridge8
  have hInt11 : (3681661610674637045133561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3681661610674637045133561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13554632215515362719959272855252962421752328540721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (78544326776301383741689 : Int) * (78544326776301383741689 : Int) * (13554632215515362719959272855252962421752328540721 : Int) = (6169211268742414520360479612489082461876572721 : Int) * 3681661610674637045133561 * 3681661610674637045133561 := rfl
  have hBridge15 : (q11EdgeS000G025082F04LogP1 * (q11EdgeS000G025082F04LogY ^ 2)) = N3.frac (6169211268742414520360479612489082461876572721) (13554632215515362719959272855252962421752328540721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13554632215515362719959272855252962421752328540721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13554632215515362719959272855252962421752328540721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6169211268742414520360479612489082461876572721 : Int) * 13554632215515362719959272855252962421752328540721 = (6169211268742414520360479612489082461876572721 : Int) * 13554632215515362719959272855252962421752328540721 := rfl
  have hBridge19 : (q11EdgeS000G025082F04LogP1 * (q11EdgeS000G025082F04LogY ^ 2)) = q11EdgeS000G025082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082F04LogY ^ 2) 1 q11EdgeS000G025082F04LogP1 q11EdgeS000G025082F04LogP2 q11EdgeS000G025082F04LogP1_exact hBridge19
theorem q11EdgeS000G025082F04LogP3_exact : (q11EdgeS000G025082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G025082F04LogP3 := by
  have hBridge1 : q11EdgeS000G025082F04LogP3 = N3.frac (484556545844145060633884347817110829236738650424174306679146487865769) (49903569074676614317046693325532852306595228654007302983402840361672237481) := rfl
  have hBridge2 : q11EdgeS000G025082F04LogP2 = N3.frac (6169211268742414520360479612489082461876572721) (13554632215515362719959272855252962421752328540721) := rfl
  have hBridge3 : q11EdgeS000G025082F04LogY = N3.frac (-280257607883) (1918765647669) := rfl
  have hInt4 : (1918765647669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918765647669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3681661610674637045133561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280257607883 : Int) * (-280257607883 : Int) * (3681661610674637045133561 : Int) = (78544326776301383741689 : Int) * 1918765647669 * 1918765647669 := rfl
  have hBridge8 : (q11EdgeS000G025082F04LogY * q11EdgeS000G025082F04LogY) = N3.frac (78544326776301383741689) (3681661610674637045133561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082F04LogY ^ 2) = (q11EdgeS000G025082F04LogY * q11EdgeS000G025082F04LogY) := pow_two q11EdgeS000G025082F04LogY
  have hBridge10 : (q11EdgeS000G025082F04LogY ^ 2) = N3.frac (78544326776301383741689) (3681661610674637045133561) := hBridge9.trans hBridge8
  have hInt11 : (13554632215515362719959272855252962421752328540721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3681661610674637045133561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (49903569074676614317046693325532852306595228654007302983402840361672237481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6169211268742414520360479612489082461876572721 : Int) * (78544326776301383741689 : Int) * (49903569074676614317046693325532852306595228654007302983402840361672237481 : Int) = (484556545844145060633884347817110829236738650424174306679146487865769 : Int) * 13554632215515362719959272855252962421752328540721 * 3681661610674637045133561 := rfl
  have hBridge15 : (q11EdgeS000G025082F04LogP2 * (q11EdgeS000G025082F04LogY ^ 2)) = N3.frac (484556545844145060633884347817110829236738650424174306679146487865769) (49903569074676614317046693325532852306595228654007302983402840361672237481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (49903569074676614317046693325532852306595228654007302983402840361672237481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (49903569074676614317046693325532852306595228654007302983402840361672237481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (484556545844145060633884347817110829236738650424174306679146487865769 : Int) * 49903569074676614317046693325532852306595228654007302983402840361672237481 = (484556545844145060633884347817110829236738650424174306679146487865769 : Int) * 49903569074676614317046693325532852306595228654007302983402840361672237481 := rfl
  have hBridge19 : (q11EdgeS000G025082F04LogP2 * (q11EdgeS000G025082F04LogY ^ 2)) = q11EdgeS000G025082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082F04LogY ^ 2) 2 q11EdgeS000G025082F04LogP2 q11EdgeS000G025082F04LogP3 q11EdgeS000G025082F04LogP2_exact hBridge19
theorem q11EdgeS000G025082F04LogP4_exact : (q11EdgeS000G025082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G025082F04LogP4 := by
  have hBridge1 : q11EdgeS000G025082F04LogP4 = N3.frac (38059167678378391873620551814545923098661947584598547584238362947226977713032672497201343841) (183728054497886910478005565396697492727949383082424992410792684151927637796572360724265389355199841) := rfl
  have hBridge2 : q11EdgeS000G025082F04LogP3 = N3.frac (484556545844145060633884347817110829236738650424174306679146487865769) (49903569074676614317046693325532852306595228654007302983402840361672237481) := rfl
  have hBridge3 : q11EdgeS000G025082F04LogY = N3.frac (-280257607883) (1918765647669) := rfl
  have hInt4 : (1918765647669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918765647669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3681661610674637045133561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280257607883 : Int) * (-280257607883 : Int) * (3681661610674637045133561 : Int) = (78544326776301383741689 : Int) * 1918765647669 * 1918765647669 := rfl
  have hBridge8 : (q11EdgeS000G025082F04LogY * q11EdgeS000G025082F04LogY) = N3.frac (78544326776301383741689) (3681661610674637045133561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082F04LogY ^ 2) = (q11EdgeS000G025082F04LogY * q11EdgeS000G025082F04LogY) := pow_two q11EdgeS000G025082F04LogY
  have hBridge10 : (q11EdgeS000G025082F04LogY ^ 2) = N3.frac (78544326776301383741689) (3681661610674637045133561) := hBridge9.trans hBridge8
  have hInt11 : (49903569074676614317046693325532852306595228654007302983402840361672237481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3681661610674637045133561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (183728054497886910478005565396697492727949383082424992410792684151927637796572360724265389355199841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (484556545844145060633884347817110829236738650424174306679146487865769 : Int) * (78544326776301383741689 : Int) * (183728054497886910478005565396697492727949383082424992410792684151927637796572360724265389355199841 : Int) = (38059167678378391873620551814545923098661947584598547584238362947226977713032672497201343841 : Int) * 49903569074676614317046693325532852306595228654007302983402840361672237481 * 3681661610674637045133561 := rfl
  have hBridge15 : (q11EdgeS000G025082F04LogP3 * (q11EdgeS000G025082F04LogY ^ 2)) = N3.frac (38059167678378391873620551814545923098661947584598547584238362947226977713032672497201343841) (183728054497886910478005565396697492727949383082424992410792684151927637796572360724265389355199841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (183728054497886910478005565396697492727949383082424992410792684151927637796572360724265389355199841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (183728054497886910478005565396697492727949383082424992410792684151927637796572360724265389355199841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (38059167678378391873620551814545923098661947584598547584238362947226977713032672497201343841 : Int) * 183728054497886910478005565396697492727949383082424992410792684151927637796572360724265389355199841 = (38059167678378391873620551814545923098661947584598547584238362947226977713032672497201343841 : Int) * 183728054497886910478005565396697492727949383082424992410792684151927637796572360724265389355199841 := rfl
  have hBridge19 : (q11EdgeS000G025082F04LogP3 * (q11EdgeS000G025082F04LogY ^ 2)) = q11EdgeS000G025082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082F04LogY ^ 2) 3 q11EdgeS000G025082F04LogP3 q11EdgeS000G025082F04LogP4 q11EdgeS000G025082F04LogP3_exact hBridge19
theorem q11EdgeS000G025082F04LogP5_exact : (q11EdgeS000G025082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G025082F04LogP5 := by
  have hBridge1 : q11EdgeS000G025082F04LogP5 = N3.frac (2989331702964600095459514247037973207041147248161287417103773672542178850281598666774687095050552851003599615087449) (676424525048807816222972126203219065542880568290588634801894610779043758528878124370525175240182371628864095784379690963801) := rfl
  have hBridge2 : q11EdgeS000G025082F04LogP4 = N3.frac (38059167678378391873620551814545923098661947584598547584238362947226977713032672497201343841) (183728054497886910478005565396697492727949383082424992410792684151927637796572360724265389355199841) := rfl
  have hBridge3 : q11EdgeS000G025082F04LogY = N3.frac (-280257607883) (1918765647669) := rfl
  have hInt4 : (1918765647669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918765647669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3681661610674637045133561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280257607883 : Int) * (-280257607883 : Int) * (3681661610674637045133561 : Int) = (78544326776301383741689 : Int) * 1918765647669 * 1918765647669 := rfl
  have hBridge8 : (q11EdgeS000G025082F04LogY * q11EdgeS000G025082F04LogY) = N3.frac (78544326776301383741689) (3681661610674637045133561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082F04LogY ^ 2) = (q11EdgeS000G025082F04LogY * q11EdgeS000G025082F04LogY) := pow_two q11EdgeS000G025082F04LogY
  have hBridge10 : (q11EdgeS000G025082F04LogY ^ 2) = N3.frac (78544326776301383741689) (3681661610674637045133561) := hBridge9.trans hBridge8
  have hInt11 : (183728054497886910478005565396697492727949383082424992410792684151927637796572360724265389355199841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3681661610674637045133561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (676424525048807816222972126203219065542880568290588634801894610779043758528878124370525175240182371628864095784379690963801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (38059167678378391873620551814545923098661947584598547584238362947226977713032672497201343841 : Int) * (78544326776301383741689 : Int) * (676424525048807816222972126203219065542880568290588634801894610779043758528878124370525175240182371628864095784379690963801 : Int) = (2989331702964600095459514247037973207041147248161287417103773672542178850281598666774687095050552851003599615087449 : Int) * 183728054497886910478005565396697492727949383082424992410792684151927637796572360724265389355199841 * 3681661610674637045133561 := rfl
  have hBridge15 : (q11EdgeS000G025082F04LogP4 * (q11EdgeS000G025082F04LogY ^ 2)) = N3.frac (2989331702964600095459514247037973207041147248161287417103773672542178850281598666774687095050552851003599615087449) (676424525048807816222972126203219065542880568290588634801894610779043758528878124370525175240182371628864095784379690963801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (676424525048807816222972126203219065542880568290588634801894610779043758528878124370525175240182371628864095784379690963801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (676424525048807816222972126203219065542880568290588634801894610779043758528878124370525175240182371628864095784379690963801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2989331702964600095459514247037973207041147248161287417103773672542178850281598666774687095050552851003599615087449 : Int) * 676424525048807816222972126203219065542880568290588634801894610779043758528878124370525175240182371628864095784379690963801 = (2989331702964600095459514247037973207041147248161287417103773672542178850281598666774687095050552851003599615087449 : Int) * 676424525048807816222972126203219065542880568290588634801894610779043758528878124370525175240182371628864095784379690963801 := rfl
  have hBridge19 : (q11EdgeS000G025082F04LogP4 * (q11EdgeS000G025082F04LogY ^ 2)) = q11EdgeS000G025082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082F04LogY ^ 2) 4 q11EdgeS000G025082F04LogP4 q11EdgeS000G025082F04LogP5 q11EdgeS000G025082F04LogP4_exact hBridge19
theorem q11EdgeS000G025082F04LogP6_exact : (q11EdgeS000G025082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G025082F04LogP6 := by
  have hBridge1 : q11EdgeS000G025082F04LogP6 = N3.frac (234795046120409053831721902408259312638159281387918316080089865466024603984586436205407465496297984450903685330539925443037119556561961361) (2490366206391020156090851799042079489110960357103781910044901433245891247556055742153643701643651047515937622743756253908783630746499444512861225361) := rfl
  have hBridge2 : q11EdgeS000G025082F04LogP5 = N3.frac (2989331702964600095459514247037973207041147248161287417103773672542178850281598666774687095050552851003599615087449) (676424525048807816222972126203219065542880568290588634801894610779043758528878124370525175240182371628864095784379690963801) := rfl
  have hBridge3 : q11EdgeS000G025082F04LogY = N3.frac (-280257607883) (1918765647669) := rfl
  have hInt4 : (1918765647669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918765647669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3681661610674637045133561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280257607883 : Int) * (-280257607883 : Int) * (3681661610674637045133561 : Int) = (78544326776301383741689 : Int) * 1918765647669 * 1918765647669 := rfl
  have hBridge8 : (q11EdgeS000G025082F04LogY * q11EdgeS000G025082F04LogY) = N3.frac (78544326776301383741689) (3681661610674637045133561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082F04LogY ^ 2) = (q11EdgeS000G025082F04LogY * q11EdgeS000G025082F04LogY) := pow_two q11EdgeS000G025082F04LogY
  have hBridge10 : (q11EdgeS000G025082F04LogY ^ 2) = N3.frac (78544326776301383741689) (3681661610674637045133561) := hBridge9.trans hBridge8
  have hInt11 : (676424525048807816222972126203219065542880568290588634801894610779043758528878124370525175240182371628864095784379690963801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3681661610674637045133561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2490366206391020156090851799042079489110960357103781910044901433245891247556055742153643701643651047515937622743756253908783630746499444512861225361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2989331702964600095459514247037973207041147248161287417103773672542178850281598666774687095050552851003599615087449 : Int) * (78544326776301383741689 : Int) * (2490366206391020156090851799042079489110960357103781910044901433245891247556055742153643701643651047515937622743756253908783630746499444512861225361 : Int) = (234795046120409053831721902408259312638159281387918316080089865466024603984586436205407465496297984450903685330539925443037119556561961361 : Int) * 676424525048807816222972126203219065542880568290588634801894610779043758528878124370525175240182371628864095784379690963801 * 3681661610674637045133561 := rfl
  have hBridge15 : (q11EdgeS000G025082F04LogP5 * (q11EdgeS000G025082F04LogY ^ 2)) = N3.frac (234795046120409053831721902408259312638159281387918316080089865466024603984586436205407465496297984450903685330539925443037119556561961361) (2490366206391020156090851799042079489110960357103781910044901433245891247556055742153643701643651047515937622743756253908783630746499444512861225361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2490366206391020156090851799042079489110960357103781910044901433245891247556055742153643701643651047515937622743756253908783630746499444512861225361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2490366206391020156090851799042079489110960357103781910044901433245891247556055742153643701643651047515937622743756253908783630746499444512861225361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (234795046120409053831721902408259312638159281387918316080089865466024603984586436205407465496297984450903685330539925443037119556561961361 : Int) * 2490366206391020156090851799042079489110960357103781910044901433245891247556055742153643701643651047515937622743756253908783630746499444512861225361 = (234795046120409053831721902408259312638159281387918316080089865466024603984586436205407465496297984450903685330539925443037119556561961361 : Int) * 2490366206391020156090851799042079489110960357103781910044901433245891247556055742153643701643651047515937622743756253908783630746499444512861225361 := rfl
  have hBridge19 : (q11EdgeS000G025082F04LogP5 * (q11EdgeS000G025082F04LogY ^ 2)) = q11EdgeS000G025082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082F04LogY ^ 2) 5 q11EdgeS000G025082F04LogP5 q11EdgeS000G025082F04LogP6 q11EdgeS000G025082F04LogP5_exact hBridge19
def q11EdgeS000G025082F04LogPositive : QI := ⟨((4249234090877 : Rat) / 1099511627776), ((4249234090941 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G025082F04LogPositive_exact : logPos q11EdgeS000G025082F04LogArgument q11EdgeS000G025082F04LogK = q11EdgeS000G025082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G025082F04LogArgument q11EdgeS000G025082F04LogK q11EdgeS000G025082F04LogDown q11EdgeS000G025082F04LogUp q11EdgeS000G025082F04LogY q11EdgeS000G025082F04LogH0 q11EdgeS000G025082F04LogP6 q11EdgeS000G025082F04LogPositive
    q11EdgeS000G025082F04LogDown_exact q11EdgeS000G025082F04LogUp_exact q11EdgeS000G025082F04LogY_exact q11EdgeS000G025082F04LogH0_exact q11EdgeS000G025082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G025082F04LogDown = N3.frac (819254019893) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G025082F04LogUp = N3.frac (409627009947) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G025082F04LogY = N3.frac (-280257607883) (1918765647669) := rfl
  have hBridge7 : q11EdgeS000G025082F04LogH0 = N3.frac (7948468707147882822861395964156904803803503590670578713283914560680932946242413762353176622755879335810332688127101210385324) (7891619458902757855934674805704222431333606630056867406022103792422177182836911450989460377802127669003414450817763061244345) := rfl
  have hBridge8 : q11EdgeS000G025082F04LogP6 = N3.frac (234795046120409053831721902408259312638159281387918316080089865466024603984586436205407465496297984450903685330539925443037119556561961361) (2490366206391020156090851799042079489110960357103781910044901433245891247556055742153643701643651047515937622743756253908783630746499444512861225361) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (819254019893 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 819254019892 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G025082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1918765647669 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1918765647668 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-280257607883 : Int) * 1 < (0 : Int) * 1918765647669 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 280257607882 rfl
  have hBridge16 : q11EdgeS000G025082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G025082F04LogY) = N3.frac (280257607883) (1918765647669) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-280257607883) (1918765647669))
  have hInt18 : (1918765647669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (7891619458902757855934674805704222431333606630056867406022103792422177182836911450989460377802127669003414450817763061244345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15142168322218833505532774098921959089105865604926737670617257974196879936505140231057394492706312927541561784495779086898289746988681805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-280257607883 : Int) * (7948468707147882822861395964156904803803503590670578713283914560680932946242413762353176622755879335810332688127101210385324 : Int) * (15142168322218833505532774098921959089105865604926737670617257974196879936505140231057394492706312927541561784495779086898289746988681805 : Int) = (-2227618826198147303463120258180684549191321356295737586052210010198591115122622314473019321299759445728394698568902460685624820929909092 : Int) * 1918765647669 * 7891619458902757855934674805704222431333606630056867406022103792422177182836911450989460377802127669003414450817763061244345 := rfl
  have hBridge22 : (q11EdgeS000G025082F04LogY * q11EdgeS000G025082F04LogH0) = N3.frac (-2227618826198147303463120258180684549191321356295737586052210010198591115122622314473019321299759445728394698568902460685624820929909092) (15142168322218833505532774098921959089105865604926737670617257974196879936505140231057394492706312927541561784495779086898289746988681805) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (15142168322218833505532774098921959089105865604926737670617257974196879936505140231057394492706312927541561784495779086898289746988681805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15142168322218833505532774098921959089105865604926737670617257974196879936505140231057394492706312927541561784495779086898289746988681805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-2227618826198147303463120258180684549191321356295737586052210010198591115122622314473019321299759445728394698568902460685624820929909092 : Int) * (15142168322218833505532774098921959089105865604926737670617257974196879936505140231057394492706312927541561784495779086898289746988681805 : Int) = (-4455237652396294606926240516361369098382642712591475172104420020397182230245244628946038642599518891456789397137804921371249641859818184 : Int) * 1 * 15142168322218833505532774098921959089105865604926737670617257974196879936505140231057394492706312927541561784495779086898289746988681805 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G025082F04LogY * q11EdgeS000G025082F04LogH0)) = N3.frac (-4455237652396294606926240516361369098382642712591475172104420020397182230245244628946038642599518891456789397137804921371249641859818184) (15142168322218833505532774098921959089105865604926737670617257974196879936505140231057394492706312927541561784495779086898289746988681805) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1918765647669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2490366206391020156090851799042079489110960357103781910044901433245891247556055742153643701643651047515937622743756253908783630746499444512861225361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4778429126938856316867296727394869484708572482604821621676631195433318888550033709476502622092542702028748346303727653357156436097292348605268897280116133333509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (280257607883 : Int) * (234795046120409053831721902408259312638159281387918316080089865466024603984586436205407465496297984450903685330539925443037119556561961361 : Int) * (4778429126938856316867296727394869484708572482604821621676631195433318888550033709476502622092542702028748346303727653357156436097292348605268897280116133333509 : Int) = (65803097968484501012333755591836731821928350146112271441607479139179346522342584813975479909302332514364596108366077669490752105296733006704535008763 : Int) * 1918765647669 * 2490366206391020156090851799042079489110960357103781910044901433245891247556055742153643701643651047515937622743756253908783630746499444512861225361 := rfl
  have hBridge32 : ((-q11EdgeS000G025082F04LogY) * q11EdgeS000G025082F04LogP6) = N3.frac (65803097968484501012333755591836731821928350146112271441607479139179346522342584813975479909302332514364596108366077669490752105296733006704535008763) (4778429126938856316867296727394869484708572482604821621676631195433318888550033709476502622092542702028748346303727653357156436097292348605268897280116133333509) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1918765647669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1918765647669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3681661610674637045133561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-280257607883 : Int) * (-280257607883 : Int) * (3681661610674637045133561 : Int) = (78544326776301383741689 : Int) * 1918765647669 * 1918765647669 := rfl
  have hBridge37 : (q11EdgeS000G025082F04LogY * q11EdgeS000G025082F04LogY) = N3.frac (78544326776301383741689) (3681661610674637045133561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G025082F04LogY ^ 2) = (q11EdgeS000G025082F04LogY * q11EdgeS000G025082F04LogY) := pow_two q11EdgeS000G025082F04LogY
  have hBridge39 : (q11EdgeS000G025082F04LogY ^ 2) = N3.frac (78544326776301383741689) (3681661610674637045133561) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3681661610674637045133561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3681661610674637045133561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3681661610674637045133561 - (78544326776301383741689 : Int) * 1) * (3681661610674637045133561 : Int) = (3603117283898335661391872 : Int) * 1 * 3681661610674637045133561 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G025082F04LogY ^ 2)) = N3.frac (3603117283898335661391872) (3681661610674637045133561) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4778429126938856316867296727394869484708572482604821621676631195433318888550033709476502622092542702028748346303727653357156436097292348605268897280116133333509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3681661610674637045133561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4676486434070103574845610546917148539683584983017691435355999113697692977881321250024912089325306835051371705469494171892180754960225553053263655161025441824768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3603117283898335661391872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (65803097968484501012333755591836731821928350146112271441607479139179346522342584813975479909302332514364596108366077669490752105296733006704535008763 : Int) * 3681661610674637045133561 * (4676486434070103574845610546917148539683584983017691435355999113697692977881321250024912089325306835051371705469494171892180754960225553053263655161025441824768 : Int) = (65803097968484501012333755591836731821928350146112271441607479139179346522342584813975479909302332514364596108366077669490752105296733006704535008763 : Int) * 4778429126938856316867296727394869484708572482604821621676631195433318888550033709476502622092542702028748346303727653357156436097292348605268897280116133333509 * (3603117283898335661391872 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G025082F04LogY) * q11EdgeS000G025082F04LogP6) / ((1 : Rat) - (q11EdgeS000G025082F04LogY ^ 2))) = N3.frac (65803097968484501012333755591836731821928350146112271441607479139179346522342584813975479909302332514364596108366077669490752105296733006704535008763) (4676486434070103574845610546917148539683584983017691435355999113697692977881321250024912089325306835051371705469494171892180754960225553053263655161025441824768) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4676486434070103574845610546917148539683584983017691435355999113697692977881321250024912089325306835051371705469494171892180754960225553053263655161025441824768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2338243217035051787422805273458574269841792491508845717677999556848846488940660625012456044662653417525685852734747085946090377480112776526631827580512720912384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (65803097968484501012333755591836731821928350146112271441607479139179346522342584813975479909302332514364596108366077669490752105296733006704535008763 : Int) * (2338243217035051787422805273458574269841792491508845717677999556848846488940660625012456044662653417525685852734747085946090377480112776526631827580512720912384 : Int) = (65803097968484501012333755591836731821928350146112271441607479139179346522342584813975479909302332514364596108366077669490752105296733006704535008763 : Int) * 1 * 4676486434070103574845610546917148539683584983017691435355999113697692977881321250024912089325306835051371705469494171892180754960225553053263655161025441824768 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G025082F04LogY) * q11EdgeS000G025082F04LogP6) / ((1 : Rat) - (q11EdgeS000G025082F04LogY ^ 2)))) = N3.frac (65803097968484501012333755591836731821928350146112271441607479139179346522342584813975479909302332514364596108366077669490752105296733006704535008763) (2338243217035051787422805273458574269841792491508845717677999556848846488940660625012456044662653417525685852734747085946090377480112776526631827580512720912384) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS000G025082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS000G025082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G025082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G025082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((409627009947 : Int) * 1099511627776 - (819254019893 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G025082F04LogUp - q11EdgeS000G025082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (819254019893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (819254019893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (819254019893 : Int) = (1 : Int) * 1099511627776 * (819254019893 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G025082F04LogUp - q11EdgeS000G025082F04LogDown) / q11EdgeS000G025082F04LogDown) = N3.frac (1) (819254019893) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (15142168322218833505532774098921959089105865604926737670617257974196879936505140231057394492706312927541561784495779086898289746988681805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2338243217035051787422805273458574269841792491508845717677999556848846488940660625012456044662653417525685852734747085946090377480112776526631827580512720912384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (81838512596226812559798184571050099444462737202809600118729984489709627112923121875435961563192869613399004845716148008113163211803947178432113965317945231933440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-4455237652396294606926240516361369098382642712591475172104420020397182230245244628946038642599518891456789397137804921371249641859818184 : Int) * 2338243217035051787422805273458574269841792491508845717677999556848846488940660625012456044662653417525685852734747085946090377480112776526631827580512720912384 - (65803097968484501012333755591836731821928350146112271441607479139179346522342584813975479909302332514364596108366077669490752105296733006704535008763 : Int) * 15142168322218833505532774098921959089105865604926737670617257974196879936505140231057394492706312927541561784495779086898289746988681805) * (81838512596226812559798184571050099444462737202809600118729984489709627112923121875435961563192869613399004845716148008113163211803947178432113965317945231933440 : Int) = (-24079115686138709918645495259981911672675033892428172826922330639881950715349025700326432260965827435613305449667695565678425884417603762043117829212184168407377 : Int) * 15142168322218833505532774098921959089105865604926737670617257974196879936505140231057394492706312927541561784495779086898289746988681805 * 2338243217035051787422805273458574269841792491508845717677999556848846488940660625012456044662653417525685852734747085946090377480112776526631827580512720912384 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G025082F04LogY * q11EdgeS000G025082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G025082F04LogY) * q11EdgeS000G025082F04LogP6) / ((1 : Rat) - (q11EdgeS000G025082F04LogY ^ 2))))) = N3.frac (-24079115686138709918645495259981911672675033892428172826922330639881950715349025700326432260965827435613305449667695565678425884417603762043117829212184168407377) (81838512596226812559798184571050099444462737202809600118729984489709627112923121875435961563192869613399004845716148008113163211803947178432113965317945231933440) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G025082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (81838512596226812559798184571050099444462737202809600118729984489709627112923121875435961563192869613399004845716148008113163211803947178432113965317945231933440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (7804728755591088539104288537125596947141908378869018566010473679514849387447654902976604610747611008968258366176237870036426850490946500628672977954668544000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-24079115686138709918645495259981911672675033892428172826922330639881950715349025700326432260965827435613305449667695565678425884417603762043117829212184168407377 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 81838512596226812559798184571050099444462737202809600118729984489709627112923121875435961563192869613399004845716148008113163211803947178432113965317945231933440) * (7804728755591088539104288537125596947141908378869018566010473679514849387447654902976604610747611008968258366176237870036426850490946500628672977954668544000000000000000000000 : Int) = (30162590972674026510825949672729734648464926116471580954604498354373517819470653843458045499322404265577665265727640198948438299424176105638221562118042951248499317194078382463 : Int) * 81838512596226812559798184571050099444462737202809600118729984489709627112923121875435961563192869613399004845716148008113163211803947178432113965317945231933440 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G025082F04LogY * q11EdgeS000G025082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G025082F04LogY) * q11EdgeS000G025082F04LogP6) / ((1 : Rat) - (q11EdgeS000G025082F04LogY ^ 2))))) + ((q11EdgeS000G025082F04LogK : Rat) * L2.lo)) = N3.frac (30162590972674026510825949672729734648464926116471580954604498354373517819470653843458045499322404265577665265727640198948438299424176105638221562118042951248499317194078382463) (7804728755591088539104288537125596947141908378869018566010473679514849387447654902976604610747611008968258366176237870036426850490946500628672977954668544000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (15142168322218833505532774098921959089105865604926737670617257974196879936505140231057394492706312927541561784495779086898289746988681805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2338243217035051787422805273458574269841792491508845717677999556848846488940660625012456044662653417525685852734747085946090377480112776526631827580512720912384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (81838512596226812559798184571050099444462737202809600118729984489709627112923121875435961563192869613399004845716148008113163211803947178432113965317945231933440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-4455237652396294606926240516361369098382642712591475172104420020397182230245244628946038642599518891456789397137804921371249641859818184 : Int) * 2338243217035051787422805273458574269841792491508845717677999556848846488940660625012456044662653417525685852734747085946090377480112776526631827580512720912384 + (65803097968484501012333755591836731821928350146112271441607479139179346522342584813975479909302332514364596108366077669490752105296733006704535008763 : Int) * 15142168322218833505532774098921959089105865604926737670617257974196879936505140231057394492706312927541561784495779086898289746988681805) * (81838512596226812559798184571050099444462737202809600118729984489709627112923121875435961563192869613399004845716148008113163211803947178432113965317945231933440 : Int) = (-24079115681532493060851580189118548781246462664893188316694471638969427175606471443762451323987543841962142173662173838092800447553251114672346518742866717793967 : Int) * 15142168322218833505532774098921959089105865604926737670617257974196879936505140231057394492706312927541561784495779086898289746988681805 * 2338243217035051787422805273458574269841792491508845717677999556848846488940660625012456044662653417525685852734747085946090377480112776526631827580512720912384 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G025082F04LogY * q11EdgeS000G025082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G025082F04LogY) * q11EdgeS000G025082F04LogP6) / ((1 : Rat) - (q11EdgeS000G025082F04LogY ^ 2))))) = N3.frac (-24079115681532493060851580189118548781246462664893188316694471638969427175606471443762451323987543841962142173662173838092800447553251114672346518742866717793967) (81838512596226812559798184571050099444462737202809600118729984489709627112923121875435961563192869613399004845716148008113163211803947178432113965317945231933440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (81838512596226812559798184571050099444462737202809600118729984489709627112923121875435961563192869613399004845716148008113163211803947178432113965317945231933440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (819254019893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (81838512596226812559798184571050099444462737202809600118729984489709627112923121875435961563192869613399004845716148008113163211803947178432113965317945231933440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-24079115681532493060851580189118548781246462664893188316694471638969427175606471443762451323987543841962142173662173838092800447553251114672346518742866717793967 : Int) * 819254019893 + (1 : Int) * 81838512596226812559798184571050099444462737202809600118729984489709627112923121875435961563192869613399004845716148008113163211803947178432113965317945231933440) * (81838512596226812559798184571050099444462737202809600118729984489709627112923121875435961563192869613399004845716148008113163211803947178432113965317945231933440 : Int) = (-24079115681432599120011454114144035168736727215584066305576496709400752856555149877770728110427297478552000798343339110855415071253830089584374418388882334899887 : Int) * 81838512596226812559798184571050099444462737202809600118729984489709627112923121875435961563192869613399004845716148008113163211803947178432113965317945231933440 * 819254019893 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G025082F04LogY * q11EdgeS000G025082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G025082F04LogY) * q11EdgeS000G025082F04LogP6) / ((1 : Rat) - (q11EdgeS000G025082F04LogY ^ 2))))) + ((q11EdgeS000G025082F04LogUp - q11EdgeS000G025082F04LogDown) / q11EdgeS000G025082F04LogDown)) = N3.frac (-24079115681432599120011454114144035168736727215584066305576496709400752856555149877770728110427297478552000798343339110855415071253830089584374418388882334899887) (81838512596226812559798184571050099444462737202809600118729984489709627112923121875435961563192869613399004845716148008113163211803947178432113965317945231933440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G025082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (81838512596226812559798184571050099444462737202809600118729984489709627112923121875435961563192869613399004845716148008113163211803947178432113965317945231933440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (7804728755591088539104288537125596947141908378869018566010473679514849387447654902976604610747611008968258366176237870036426850490946500628672977954668544000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-24079115681432599120011454114144035168736727215584066305576496709400752856555149877770728110427297478552000798343339110855415071253830089584374418388882334899887 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 81838512596226812559798184571050099444462737202809600118729984489709627112923121875435961563192869613399004845716148008113163211803947178432113965317945231933440) * (7804728755591088539104288537125596947141908378869018566010473679514849387447654902976604610747611008968258366176237870036426850490946500628672977954668544000000000000000000000 : Int) = (30162590973122836210754717088865068413427799173290581877571704389386531226177106759555110653704735034955747581239678780081651804428874912449308444718267018610148132710732174977 : Int) * 81838512596226812559798184571050099444462737202809600118729984489709627112923121875435961563192869613399004845716148008113163211803947178432113965317945231933440 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G025082F04LogY * q11EdgeS000G025082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G025082F04LogY) * q11EdgeS000G025082F04LogP6) / ((1 : Rat) - (q11EdgeS000G025082F04LogY ^ 2))))) + ((q11EdgeS000G025082F04LogUp - q11EdgeS000G025082F04LogDown) / q11EdgeS000G025082F04LogDown)) + ((q11EdgeS000G025082F04LogK : Rat) * L2.hi)) = N3.frac (30162590973122836210754717088865068413427799173290581877571704389386531226177106759555110653704735034955747581239678780081651804428874912449308444718267018610148132710732174977) (7804728755591088539104288537125596947141908378869018566010473679514849387447654902976604610747611008968258366176237870036426850490946500628672977954668544000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (7804728755591088539104288537125596947141908378869018566010473679514849387447654902976604610747611008968258366176237870036426850490946500628672977954668544000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4249234090877 : Int) * 7804728755591088539104288537125596947141908378869018566010473679514849387447654902976604610747611008968258366176237870036426850490946500628672977954668544000000000000000000000 ≤ (30162590972674026510825949672729734648464926116471580954604498354373517819470653843458045499322404265577665265727640198948438299424176105638221562118042951248499317194078382463 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 823385130792044939346814195744380174919157238602609475721771100804497008162161373036090078350508920917767776714751173567698679841790688008650105011222637285667210026222092288 rfl
  have hInt115 : (30162590972674026510825949672729734648464926116471580954604498354373517819470653843458045499322404265577665265727640198948438299424176105638221562118042951248499317194078382463 : Int) * 1099511627776 < ((4249234090877 : Int)+1) * 7804728755591088539104288537125596947141908378869018566010473679514849387447654902976604610747611008968258366176237870036426850490946500628672977954668544000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6981343624799043599757474341381216772222751140266409090288702578710352379285493529940514532397102088050490589461486696468728170649155812620022872943445906714332789973777907711 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G025082F04LogY * q11EdgeS000G025082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G025082F04LogY) * q11EdgeS000G025082F04LogP6) / ((1 : Rat) - (q11EdgeS000G025082F04LogY ^ 2))))) + ((q11EdgeS000G025082F04LogK : Rat) * L2.lo))) = N3.frac (4249234090877) 1099511627776 := root129_rdn_cert (4249234090877 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (7804728755591088539104288537125596947141908378869018566010473679514849387447654902976604610747611008968258366176237870036426850490946500628672977954668544000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4249234090941 : Int)-1) * 7804728755591088539104288537125596947141908378869018566010473679514849387447654902976604610747611008968258366176237870036426850490946500628672977954668544000000000000000000000 < (30162590973122836210754717088865068413427799173290581877571704389386531226177106759555110653704735034955747581239678780081651804428874912449308444718267018610148132710732174977 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2596957258890639940047031380214923413691570787573531240991149442092146379945963196755243692996757261878245973504788946735514704375255159936028261005067189264005053738125361151 rfl
  have hInt119 : (30162590973122836210754717088865068413427799173290581877571704389386531226177106759555110653704735034955747581239678780081651804428874912449308444718267018610148132710732174977 : Int) * 1099511627776 ≤ (4249234090941 : Int) * 7804728755591088539104288537125596947141908378869018566010473679514849387447654902976604610747611008968258366176237870036426850490946500628672977954668544000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5207771496700448599057257156910673533450337591295487325019324237422703007501691706221360917750853747090012392671448923300912146115691340692644716949601354735994946261874638848 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G025082F04LogY * q11EdgeS000G025082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G025082F04LogY) * q11EdgeS000G025082F04LogP6) / ((1 : Rat) - (q11EdgeS000G025082F04LogY ^ 2))))) + ((q11EdgeS000G025082F04LogUp - q11EdgeS000G025082F04LogDown) / q11EdgeS000G025082F04LogDown)) + ((q11EdgeS000G025082F04LogK : Rat) * L2.hi))) = N3.frac (4249234090941) 1099511627776 := root129_rup_cert (4249234090941 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G025082F04LogPositive.lo = N3.frac (4249234090877) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G025082F04LogPositive.hi = N3.frac (4249234090941) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4249234090877 : Int) * 1099511627776 = (4249234090877 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G025082F04LogY * q11EdgeS000G025082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G025082F04LogY) * q11EdgeS000G025082F04LogP6) / ((1 : Rat) - (q11EdgeS000G025082F04LogY ^ 2))))) + ((q11EdgeS000G025082F04LogK : Rat) * L2.lo))) = q11EdgeS000G025082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4249234090941 : Int) * 1099511627776 = (4249234090941 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G025082F04LogY * q11EdgeS000G025082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G025082F04LogY) * q11EdgeS000G025082F04LogP6) / ((1 : Rat) - (q11EdgeS000G025082F04LogY ^ 2))))) + ((q11EdgeS000G025082F04LogUp - q11EdgeS000G025082F04LogDown) / q11EdgeS000G025082F04LogDown)) + ((q11EdgeS000G025082F04LogK : Rat) * L2.hi))) = q11EdgeS000G025082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G025082F04LogValue : QI := ⟨((4249234090877 : Rat) / 1099511627776), ((4249234090941 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G025082F04LogValue_exact : logI q11EdgeS000G025082F04LogArgument = q11EdgeS000G025082F04LogValue := by
  refine q11LogI082_exact q11EdgeS000G025082F04LogArgument q11EdgeS000G025082F04LogK q11EdgeS000G025082F04LogPositive q11EdgeS000G025082F04LogValue q11EdgeS000G025082F04LogK_exact q11EdgeS000G025082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G025082F04LogArgument = N3.frac (1193083983574000910118645115307564702514901001) (25019134805079167728249128057097050025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25019134805079167728249128057097050025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25019134805079167728249128057097050024999999 rfl
  have hInt7 : (0 : Int) * 25019134805079167728249128057097050025000000 < (1193083983574000910118645115307564702514901001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1193083983574000910118645115307564702514901000 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G025082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G025082F04LogPositive.lo = N3.frac (4249234090877) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G025082F04LogPositive.hi = N3.frac (4249234090941) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G025082F04LogValue.lo = N3.frac (4249234090877) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G025082F04LogValue.hi = N3.frac (4249234090941) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4249234090877 : Int) * 1099511627776 = (4249234090877 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G025082F04LogPositive.lo = q11EdgeS000G025082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4249234090941 : Int) * 1099511627776 = (4249234090941 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G025082F04LogPositive.hi = q11EdgeS000G025082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G025082F04AtanMagnitude : Rat := ((34540321665483440330749 : Rat) / 223970576050000000000)
def q11EdgeS000G025082F04AtanReduced : Rat := ((223970576050000000000 : Rat) / 34540321665483440330749)
def q11EdgeS000G025082F04AtanRatio : Rat := ((223970576050000000000 : Rat) / 34540321665483440330749)
def q11EdgeS000G025082F04AtanDown : Rat := ((891198463 : Rat) / 137438953472)
def q11EdgeS000G025082F04AtanUp : Rat := ((7129587705 : Rat) / 1099511627776)
def q11EdgeS000G025082F04AtanIndex : Nat := 0
theorem q11EdgeS000G025082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G025082F04AtanArgument = q11EdgeS000G025082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS000G025082F04AtanArgument = N3.frac (34540321665483440330749) (223970576050000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (223970576050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 223970576049999999999 rfl
  have hInt5 : (0 : Int) * 223970576050000000000 ≤ (34540321665483440330749 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34540321665483440330749 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G025082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G025082F04AtanMagnitude = N3.frac (34540321665483440330749) (223970576050000000000) := rfl
  have hInt8 : (223970576050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (223970576050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34540321665483440330749 : Int) * 223970576050000000000 = (34540321665483440330749 : Int) * 223970576050000000000 := rfl
  have hBridge11 : q11EdgeS000G025082F04AtanArgument = q11EdgeS000G025082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G025082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS000G025082F04AtanMagnitude = q11EdgeS000G025082F04AtanReduced := by
  have hBridge1 : q11EdgeS000G025082F04AtanMagnitude = N3.frac (34540321665483440330749) (223970576050000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (223970576050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 223970576049999999999 rfl
  have hInt5 : (1 : Int) * 223970576050000000000 < (34540321665483440330749 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34316351089433440330748 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G025082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (223970576050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34540321665483440330749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34540321665483440330749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 223970576050000000000 * (34540321665483440330749 : Int) = (223970576050000000000 : Int) * 1 * (34540321665483440330749 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G025082F04AtanMagnitude) = N3.frac (223970576050000000000) (34540321665483440330749) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G025082F04AtanReduced = N3.frac (223970576050000000000) (34540321665483440330749) := rfl
  have hInt14 : (34540321665483440330749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (34540321665483440330749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (223970576050000000000 : Int) * 34540321665483440330749 = (223970576050000000000 : Int) * 34540321665483440330749 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G025082F04AtanMagnitude) = q11EdgeS000G025082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G025082F04AtanIndex_exact : atIdx q11EdgeS000G025082F04AtanReduced = q11EdgeS000G025082F04AtanIndex := by
  have hBridge1 : q11EdgeS000G025082F04AtanReduced = N3.frac (223970576050000000000) (34540321665483440330749) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (34540321665483440330749 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34540321665483440330748 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (223970576050000000000 : Int) * 8 < (1 : Int) * 34540321665483440330749 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32748557057083440330748 rfl
  have hBridge13 : q11EdgeS000G025082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G025082F04AtanIndex]
theorem q11EdgeS000G025082F04AtanRatio_exact : (q11EdgeS000G025082F04AtanReduced - (q11EdgeS000G025082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS000G025082F04AtanReduced * ((q11EdgeS000G025082F04AtanIndex : Rat) / 4)) = q11EdgeS000G025082F04AtanRatio := by
  have hBridge1 : q11EdgeS000G025082F04AtanReduced = N3.frac (223970576050000000000) (34540321665483440330749) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G025082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G025082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G025082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G025082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (34540321665483440330749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34540321665483440330749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((223970576050000000000 : Int) * 1 - (0 : Int) * 34540321665483440330749) * (34540321665483440330749 : Int) = (223970576050000000000 : Int) * 34540321665483440330749 * 1 := rfl
  have hBridge16 : (q11EdgeS000G025082F04AtanReduced - ((q11EdgeS000G025082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (223970576050000000000) (34540321665483440330749) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (34540321665483440330749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (223970576050000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 34540321665483440330749 * 1 := rfl
  have hBridge22 : (q11EdgeS000G025082F04AtanReduced * ((q11EdgeS000G025082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G025082F04AtanReduced * ((q11EdgeS000G025082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (34540321665483440330749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34540321665483440330749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (223970576050000000000 : Int) * 1 * (34540321665483440330749 : Int) = (223970576050000000000 : Int) * 34540321665483440330749 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G025082F04AtanReduced - ((q11EdgeS000G025082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G025082F04AtanReduced * ((q11EdgeS000G025082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (223970576050000000000) (34540321665483440330749) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G025082F04AtanRatio = N3.frac (223970576050000000000) (34540321665483440330749) := rfl
  have hInt35 : (34540321665483440330749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (34540321665483440330749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (223970576050000000000 : Int) * 34540321665483440330749 = (223970576050000000000 : Int) * 34540321665483440330749 := rfl
  have hBridge38 : ((q11EdgeS000G025082F04AtanReduced - ((q11EdgeS000G025082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G025082F04AtanReduced * ((q11EdgeS000G025082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G025082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G025082F04AtanDown_exact : rdn q11EdgeS000G025082F04AtanRatio = q11EdgeS000G025082F04AtanDown := by
  have hBridge1 : q11EdgeS000G025082F04AtanRatio = N3.frac (223970576050000000000) (34540321665483440330749) := rfl
  have hInt2 : 0 < (34540321665483440330749 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (7129587704 : Int) * 34540321665483440330749 ≤ (223970576050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8228362967074236489704 rfl
  have hInt4 : (223970576050000000000 : Int) * 1099511627776 < ((7129587704 : Int)+1) * 34540321665483440330749 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26311958698409203841044 rfl
  have hBridge5 : (rdn q11EdgeS000G025082F04AtanRatio) = N3.frac (7129587704) 1099511627776 := root129_rdn_cert (7129587704 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G025082F04AtanDown = N3.frac (891198463) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7129587704 : Int) * 137438953472 = (891198463 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G025082F04AtanRatio) = q11EdgeS000G025082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G025082F04AtanUp_exact : rup q11EdgeS000G025082F04AtanRatio = q11EdgeS000G025082F04AtanUp := by
  have hBridge1 : q11EdgeS000G025082F04AtanRatio = N3.frac (223970576050000000000) (34540321665483440330749) := rfl
  have hInt2 : 0 < (34540321665483440330749 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((7129587705 : Int)-1) * 34540321665483440330749 < (223970576050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8228362967074236489703 rfl
  have hInt4 : (223970576050000000000 : Int) * 1099511627776 ≤ (7129587705 : Int) * 34540321665483440330749 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26311958698409203841045 rfl
  have hBridge5 : (rup q11EdgeS000G025082F04AtanRatio) = N3.frac (7129587705) 1099511627776 := root129_rup_cert (7129587705 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G025082F04AtanUp = N3.frac (7129587705) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7129587705 : Int) * 1099511627776 = (7129587705 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G025082F04AtanRatio) = q11EdgeS000G025082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G025082F04AtanH0 : Rat := ((8332888062392320141065417559548393265513510137930646173440413578582331032129095214926065390031809242125735531087557 : Rat) / (3465 * 2 ^ 370))
def q11EdgeS000G025082F04AtanH1 : Rat := ((147044824933071803304590497124929753561238228340108548453816483261028673658754551382929334587 : Rat) / (3465 * 2 ^ 296))
def q11EdgeS000G025082F04AtanH2 : Rat := ((4670670485427805587865893597104920384920840678307747828671547244787397 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS000G025082F04AtanH3 : Rat := ((35323225228676141092695178085702858099111391295 : Rat) / (693 * 2 ^ 148))
def q11EdgeS000G025082F04AtanH4 : Rat := ((207776977133960307341303 : Rat) / (99 * 2 ^ 74))
def q11EdgeS000G025082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G025082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G025082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G025082F04AtanP1 : Rat := ((794234700453562369 : Rat) / (1 * 2 ^ 74))
def q11EdgeS000G025082F04AtanP2 : Rat := ((630808759404559944353727422572892161 : Rat) / (1 * 2 ^ 148))
def q11EdgeS000G025082F04AtanP3 : Rat := ((501010206069163961337282631112539017386611743724689409 : Rat) / (1 * 2 ^ 222))
def q11EdgeS000G025082F04AtanP4 : Rat := ((397919690941519994041436453490440410902306664624459386717283312135249921 : Rat) / (1 * 2 ^ 296))
def q11EdgeS000G025082F04AtanP5 : Rat := ((316041626539512247706685718165343694628952734708191752043143791012524732726689102575822849 : Rat) / (1 * 2 ^ 370))
def q11EdgeS000G025082F04AtanP6 : Rat := ((251011226585466137039519666535695491170057506400260642069736670674644165399043727824186826619434513516769281 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS000G025082F04AtanH6_exact : hsum (-q11EdgeS000G025082F04AtanDown ^ 2) 6 0 = q11EdgeS000G025082F04AtanH6 := by
  have hBridge1 : q11EdgeS000G025082F04AtanDown = N3.frac (891198463) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (891198463 : Int) * (891198463 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (794234700453562369 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G025082F04AtanDown * q11EdgeS000G025082F04AtanDown) = N3.frac (794234700453562369) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082F04AtanDown ^ 2) = (q11EdgeS000G025082F04AtanDown * q11EdgeS000G025082F04AtanDown) := pow_two q11EdgeS000G025082F04AtanDown
  have hBridge8 : (q11EdgeS000G025082F04AtanDown ^ 2) = N3.frac (794234700453562369) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G025082F04AtanDown ^ 2)) = N3.frac (-794234700453562369) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (794234700453562369) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G025082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G025082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G025082F04AtanH5_exact : hsum (-q11EdgeS000G025082F04AtanDown ^ 2) 5 1 = q11EdgeS000G025082F04AtanH5 := by
  have hBridge1 : q11EdgeS000G025082F04AtanDown = N3.frac (891198463) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (891198463 : Int) * (891198463 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (794234700453562369 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G025082F04AtanDown * q11EdgeS000G025082F04AtanDown) = N3.frac (794234700453562369) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082F04AtanDown ^ 2) = (q11EdgeS000G025082F04AtanDown * q11EdgeS000G025082F04AtanDown) := pow_two q11EdgeS000G025082F04AtanDown
  have hBridge8 : (q11EdgeS000G025082F04AtanDown ^ 2) = N3.frac (794234700453562369) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G025082F04AtanDown ^ 2)) = N3.frac (-794234700453562369) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (794234700453562369) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G025082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G025082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-794234700453562369 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G025082F04AtanDown ^ 2)) * q11EdgeS000G025082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G025082F04AtanDown ^ 2)) * q11EdgeS000G025082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G025082F04AtanDown ^ 2)) * q11EdgeS000G025082F04AtanH6)) = q11EdgeS000G025082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G025082F04AtanDown ^ 2) 5 0 q11EdgeS000G025082F04AtanH6 q11EdgeS000G025082F04AtanH5 q11EdgeS000G025082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f347f5a18976e0ba : q11EdgeS000G025082F04AtanH4 = N3.frac (207776977133960307341303) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS000G025082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082F04AtanH4_exact : hsum (-q11EdgeS000G025082F04AtanDown ^ 2) 4 2 = q11EdgeS000G025082F04AtanH4 := by
  have hBridge1 : q11EdgeS000G025082F04AtanDown = N3.frac (891198463) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (891198463 : Int) * (891198463 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (794234700453562369 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G025082F04AtanDown * q11EdgeS000G025082F04AtanDown) = N3.frac (794234700453562369) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082F04AtanDown ^ 2) = (q11EdgeS000G025082F04AtanDown * q11EdgeS000G025082F04AtanDown) := pow_two q11EdgeS000G025082F04AtanDown
  have hBridge8 : (q11EdgeS000G025082F04AtanDown ^ 2) = N3.frac (794234700453562369) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G025082F04AtanDown ^ 2)) = N3.frac (-794234700453562369) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (794234700453562369) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G025082F04AtanH4 = N3.frac (207776977133960307341303) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_f347f5a18976e0ba
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G025082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-794234700453562369 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-794234700453562369 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G025082F04AtanDown ^ 2)) * q11EdgeS000G025082F04AtanH5) = N3.frac (-794234700453562369) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-794234700453562369 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207776977133960307341303 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G025082F04AtanDown ^ 2)) * q11EdgeS000G025082F04AtanH5)) = N3.frac (207776977133960307341303) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207776977133960307341303 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207776977133960307341303 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G025082F04AtanDown ^ 2)) * q11EdgeS000G025082F04AtanH5)) = q11EdgeS000G025082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G025082F04AtanDown ^ 2) 4 1 q11EdgeS000G025082F04AtanH5 q11EdgeS000G025082F04AtanH4 q11EdgeS000G025082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_905547128502ce7b : q11EdgeS000G025082F04AtanH3 = N3.frac (35323225228676141092695178085702858099111391295) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS000G025082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082F04AtanH3_exact : hsum (-q11EdgeS000G025082F04AtanDown ^ 2) 3 3 = q11EdgeS000G025082F04AtanH3 := by
  have hBridge1 : q11EdgeS000G025082F04AtanDown = N3.frac (891198463) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (891198463 : Int) * (891198463 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (794234700453562369 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G025082F04AtanDown * q11EdgeS000G025082F04AtanDown) = N3.frac (794234700453562369) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082F04AtanDown ^ 2) = (q11EdgeS000G025082F04AtanDown * q11EdgeS000G025082F04AtanDown) := pow_two q11EdgeS000G025082F04AtanDown
  have hBridge8 : (q11EdgeS000G025082F04AtanDown ^ 2) = N3.frac (794234700453562369) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G025082F04AtanDown ^ 2)) = N3.frac (-794234700453562369) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (794234700453562369) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G025082F04AtanH3 = N3.frac (35323225228676141092695178085702858099111391295) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_905547128502ce7b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G025082F04AtanH4 = N3.frac (207776977133960307341303) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_f347f5a18976e0ba
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-794234700453562369 : Int) * (207776977133960307341303 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-165023685195137642485665453163789480226807 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G025082F04AtanDown ^ 2)) * q11EdgeS000G025082F04AtanH4) = N3.frac (-165023685195137642485665453163789480226807) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-165023685195137642485665453163789480226807 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35323225228676141092695178085702858099111391295 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G025082F04AtanDown ^ 2)) * q11EdgeS000G025082F04AtanH4)) = N3.frac (35323225228676141092695178085702858099111391295) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35323225228676141092695178085702858099111391295 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35323225228676141092695178085702858099111391295 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G025082F04AtanDown ^ 2)) * q11EdgeS000G025082F04AtanH4)) = q11EdgeS000G025082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G025082F04AtanDown ^ 2) 3 2 q11EdgeS000G025082F04AtanH4 q11EdgeS000G025082F04AtanH3 q11EdgeS000G025082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_8c229bec9bf36ab0 : q11EdgeS000G025082F04AtanH2 = N3.frac (4670670485427805587865893597104920384920840678307747828671547244787397) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS000G025082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082F04AtanH2_exact : hsum (-q11EdgeS000G025082F04AtanDown ^ 2) 2 4 = q11EdgeS000G025082F04AtanH2 := by
  have hBridge1 : q11EdgeS000G025082F04AtanDown = N3.frac (891198463) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (891198463 : Int) * (891198463 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (794234700453562369 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G025082F04AtanDown * q11EdgeS000G025082F04AtanDown) = N3.frac (794234700453562369) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082F04AtanDown ^ 2) = (q11EdgeS000G025082F04AtanDown * q11EdgeS000G025082F04AtanDown) := pow_two q11EdgeS000G025082F04AtanDown
  have hBridge8 : (q11EdgeS000G025082F04AtanDown ^ 2) = N3.frac (794234700453562369) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G025082F04AtanDown ^ 2)) = N3.frac (-794234700453562369) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (794234700453562369) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G025082F04AtanH2 = N3.frac (4670670485427805587865893597104920384920840678307747828671547244787397) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_8c229bec9bf36ab0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G025082F04AtanH3 = N3.frac (35323225228676141092695178085702858099111391295) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_905547128502ce7b
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-794234700453562369 : Int) * (35323225228676141092695178085702858099111391295 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-28054931208551312033353344246125857358918579481270735930646177855 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G025082F04AtanDown ^ 2)) * q11EdgeS000G025082F04AtanH3) = N3.frac (-28054931208551312033353344246125857358918579481270735930646177855) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-28054931208551312033353344246125857358918579481270735930646177855 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4670670485427805587865893597104920384920840678307747828671547244787397 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G025082F04AtanDown ^ 2)) * q11EdgeS000G025082F04AtanH3)) = N3.frac (4670670485427805587865893597104920384920840678307747828671547244787397) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4670670485427805587865893597104920384920840678307747828671547244787397 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4670670485427805587865893597104920384920840678307747828671547244787397 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G025082F04AtanDown ^ 2)) * q11EdgeS000G025082F04AtanH3)) = q11EdgeS000G025082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G025082F04AtanDown ^ 2) 2 3 q11EdgeS000G025082F04AtanH3 q11EdgeS000G025082F04AtanH2 q11EdgeS000G025082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d25f1d6980a2a519 : q11EdgeS000G025082F04AtanH1 = N3.frac (147044824933071803304590497124929753561238228340108548453816483261028673658754551382929334587) (((3465 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS000G025082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082F04AtanH1_exact : hsum (-q11EdgeS000G025082F04AtanDown ^ 2) 1 5 = q11EdgeS000G025082F04AtanH1 := by
  have hBridge1 : q11EdgeS000G025082F04AtanDown = N3.frac (891198463) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (891198463 : Int) * (891198463 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (794234700453562369 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G025082F04AtanDown * q11EdgeS000G025082F04AtanDown) = N3.frac (794234700453562369) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082F04AtanDown ^ 2) = (q11EdgeS000G025082F04AtanDown * q11EdgeS000G025082F04AtanDown) := pow_two q11EdgeS000G025082F04AtanDown
  have hBridge8 : (q11EdgeS000G025082F04AtanDown ^ 2) = N3.frac (794234700453562369) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G025082F04AtanDown ^ 2)) = N3.frac (-794234700453562369) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (794234700453562369) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G025082F04AtanH1 = N3.frac (147044824933071803304590497124929753561238228340108548453816483261028673658754551382929334587) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_d25f1d6980a2a519
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G025082F04AtanH2 = N3.frac (4670670485427805587865893597104920384920840678307747828671547244787397) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_8c229bec9bf36ab0
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-794234700453562369 : Int) * (4670670485427805587865893597104920384920840678307747828671547244787397 : Int) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (-3709608573911047912926007122232439664646327651224638979905426740726417911317094684663493 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G025082F04AtanDown ^ 2)) * q11EdgeS000G025082F04AtanH2) = N3.frac (-3709608573911047912926007122232439664646327651224638979905426740726417911317094684663493) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) + (-3709608573911047912926007122232439664646327651224638979905426740726417911317094684663493 : Int) * 3) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (147044824933071803304590497124929753561238228340108548453816483261028673658754551382929334587 : Int) * 3 * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G025082F04AtanDown ^ 2)) * q11EdgeS000G025082F04AtanH2)) = N3.frac (147044824933071803304590497124929753561238228340108548453816483261028673658754551382929334587) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (147044824933071803304590497124929753561238228340108548453816483261028673658754551382929334587 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) = (147044824933071803304590497124929753561238228340108548453816483261028673658754551382929334587 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G025082F04AtanDown ^ 2)) * q11EdgeS000G025082F04AtanH2)) = q11EdgeS000G025082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G025082F04AtanDown ^ 2) 1 4 q11EdgeS000G025082F04AtanH2 q11EdgeS000G025082F04AtanH1 q11EdgeS000G025082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ce2126f4b5e4c50e : q11EdgeS000G025082F04AtanH0 = N3.frac (8332888062392320141065417559548393265513510137930646173440413578582331032129095214926065390031809242125735531087557) (((3465 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS000G025082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082F04AtanH0_exact : hsum (-q11EdgeS000G025082F04AtanDown ^ 2) 0 6 = q11EdgeS000G025082F04AtanH0 := by
  have hBridge1 : q11EdgeS000G025082F04AtanDown = N3.frac (891198463) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (891198463 : Int) * (891198463 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (794234700453562369 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G025082F04AtanDown * q11EdgeS000G025082F04AtanDown) = N3.frac (794234700453562369) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082F04AtanDown ^ 2) = (q11EdgeS000G025082F04AtanDown * q11EdgeS000G025082F04AtanDown) := pow_two q11EdgeS000G025082F04AtanDown
  have hBridge8 : (q11EdgeS000G025082F04AtanDown ^ 2) = N3.frac (794234700453562369) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G025082F04AtanDown ^ 2)) = N3.frac (-794234700453562369) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (794234700453562369) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G025082F04AtanH0 = N3.frac (8332888062392320141065417559548393265513510137930646173440413578582331032129095214926065390031809242125735531087557) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_ce2126f4b5e4c50e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G025082F04AtanH1 = N3.frac (147044824933071803304590497124929753561238228340108548453816483261028673658754551382929334587) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_d25f1d6980a2a519
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-794234700453562369 : Int) * (147044824933071803304590497124929753561238228340108548453816483261028673658754551382929334587 : Int) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (-116788102483964802921914755660801539791654803898059008367954969391742421553879834092848077091679224054873356603 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G025082F04AtanDown ^ 2)) * q11EdgeS000G025082F04AtanH1) = N3.frac (-116788102483964802921914755660801539791654803898059008367954969391742421553879834092848077091679224054873356603) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) + (-116788102483964802921914755660801539791654803898059008367954969391742421553879834092848077091679224054873356603 : Int) * 1) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (8332888062392320141065417559548393265513510137930646173440413578582331032129095214926065390031809242125735531087557 : Int) * 1 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G025082F04AtanDown ^ 2)) * q11EdgeS000G025082F04AtanH1)) = N3.frac (8332888062392320141065417559548393265513510137930646173440413578582331032129095214926065390031809242125735531087557) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8332888062392320141065417559548393265513510137930646173440413578582331032129095214926065390031809242125735531087557 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) = (8332888062392320141065417559548393265513510137930646173440413578582331032129095214926065390031809242125735531087557 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G025082F04AtanDown ^ 2)) * q11EdgeS000G025082F04AtanH1)) = q11EdgeS000G025082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G025082F04AtanDown ^ 2) 0 5 q11EdgeS000G025082F04AtanH1 q11EdgeS000G025082F04AtanH0 q11EdgeS000G025082F04AtanH1_exact hBridge33
theorem q11EdgeS000G025082F04AtanP0_exact : (q11EdgeS000G025082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G025082F04AtanP0 := by
  have hBridge1 : q11EdgeS000G025082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G025082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_584f969a5e37bfad : q11EdgeS000G025082F04AtanP1 = N3.frac (794234700453562369) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS000G025082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082F04AtanP1_exact : (q11EdgeS000G025082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G025082F04AtanP1 := by
  have hBridge1 : q11EdgeS000G025082F04AtanP1 = N3.frac (794234700453562369) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_584f969a5e37bfad
  have hBridge2 : q11EdgeS000G025082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G025082F04AtanDown = N3.frac (891198463) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (891198463 : Int) * (891198463 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (794234700453562369 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G025082F04AtanDown * q11EdgeS000G025082F04AtanDown) = N3.frac (794234700453562369) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082F04AtanDown ^ 2) = (q11EdgeS000G025082F04AtanDown * q11EdgeS000G025082F04AtanDown) := pow_two q11EdgeS000G025082F04AtanDown
  have hBridge10 : (q11EdgeS000G025082F04AtanDown ^ 2) = N3.frac (794234700453562369) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (794234700453562369 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (794234700453562369 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G025082F04AtanP0 * (q11EdgeS000G025082F04AtanDown ^ 2)) = N3.frac (794234700453562369) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (794234700453562369 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (794234700453562369 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G025082F04AtanP0 * (q11EdgeS000G025082F04AtanDown ^ 2)) = q11EdgeS000G025082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082F04AtanDown ^ 2) 0 q11EdgeS000G025082F04AtanP0 q11EdgeS000G025082F04AtanP1 q11EdgeS000G025082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e1c8d7847f58ec64 : q11EdgeS000G025082F04AtanP2 = N3.frac (630808759404559944353727422572892161) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS000G025082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082F04AtanP2_exact : (q11EdgeS000G025082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G025082F04AtanP2 := by
  have hBridge1 : q11EdgeS000G025082F04AtanP2 = N3.frac (630808759404559944353727422572892161) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_e1c8d7847f58ec64
  have hBridge2 : q11EdgeS000G025082F04AtanP1 = N3.frac (794234700453562369) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_584f969a5e37bfad
  have hBridge3 : q11EdgeS000G025082F04AtanDown = N3.frac (891198463) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (891198463 : Int) * (891198463 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (794234700453562369 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G025082F04AtanDown * q11EdgeS000G025082F04AtanDown) = N3.frac (794234700453562369) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082F04AtanDown ^ 2) = (q11EdgeS000G025082F04AtanDown * q11EdgeS000G025082F04AtanDown) := pow_two q11EdgeS000G025082F04AtanDown
  have hBridge10 : (q11EdgeS000G025082F04AtanDown ^ 2) = N3.frac (794234700453562369) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (794234700453562369 : Int) * (794234700453562369 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (630808759404559944353727422572892161 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G025082F04AtanP1 * (q11EdgeS000G025082F04AtanDown ^ 2)) = N3.frac (630808759404559944353727422572892161) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (630808759404559944353727422572892161 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (630808759404559944353727422572892161 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G025082F04AtanP1 * (q11EdgeS000G025082F04AtanDown ^ 2)) = q11EdgeS000G025082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082F04AtanDown ^ 2) 1 q11EdgeS000G025082F04AtanP1 q11EdgeS000G025082F04AtanP2 q11EdgeS000G025082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_20ac8853571f05ca : q11EdgeS000G025082F04AtanP3 = N3.frac (501010206069163961337282631112539017386611743724689409) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS000G025082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082F04AtanP3_exact : (q11EdgeS000G025082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G025082F04AtanP3 := by
  have hBridge1 : q11EdgeS000G025082F04AtanP3 = N3.frac (501010206069163961337282631112539017386611743724689409) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_20ac8853571f05ca
  have hBridge2 : q11EdgeS000G025082F04AtanP2 = N3.frac (630808759404559944353727422572892161) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_e1c8d7847f58ec64
  have hBridge3 : q11EdgeS000G025082F04AtanDown = N3.frac (891198463) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (891198463 : Int) * (891198463 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (794234700453562369 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G025082F04AtanDown * q11EdgeS000G025082F04AtanDown) = N3.frac (794234700453562369) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082F04AtanDown ^ 2) = (q11EdgeS000G025082F04AtanDown * q11EdgeS000G025082F04AtanDown) := pow_two q11EdgeS000G025082F04AtanDown
  have hBridge10 : (q11EdgeS000G025082F04AtanDown ^ 2) = N3.frac (794234700453562369) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (630808759404559944353727422572892161 : Int) * (794234700453562369 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (501010206069163961337282631112539017386611743724689409 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G025082F04AtanP2 * (q11EdgeS000G025082F04AtanDown ^ 2)) = N3.frac (501010206069163961337282631112539017386611743724689409) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (501010206069163961337282631112539017386611743724689409 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (501010206069163961337282631112539017386611743724689409 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G025082F04AtanP2 * (q11EdgeS000G025082F04AtanDown ^ 2)) = q11EdgeS000G025082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082F04AtanDown ^ 2) 2 q11EdgeS000G025082F04AtanP2 q11EdgeS000G025082F04AtanP3 q11EdgeS000G025082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_8450cdd25888859a : q11EdgeS000G025082F04AtanP4 = N3.frac (397919690941519994041436453490440410902306664624459386717283312135249921) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS000G025082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082F04AtanP4_exact : (q11EdgeS000G025082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G025082F04AtanP4 := by
  have hBridge1 : q11EdgeS000G025082F04AtanP4 = N3.frac (397919690941519994041436453490440410902306664624459386717283312135249921) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_8450cdd25888859a
  have hBridge2 : q11EdgeS000G025082F04AtanP3 = N3.frac (501010206069163961337282631112539017386611743724689409) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_20ac8853571f05ca
  have hBridge3 : q11EdgeS000G025082F04AtanDown = N3.frac (891198463) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (891198463 : Int) * (891198463 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (794234700453562369 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G025082F04AtanDown * q11EdgeS000G025082F04AtanDown) = N3.frac (794234700453562369) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082F04AtanDown ^ 2) = (q11EdgeS000G025082F04AtanDown * q11EdgeS000G025082F04AtanDown) := pow_two q11EdgeS000G025082F04AtanDown
  have hBridge10 : (q11EdgeS000G025082F04AtanDown ^ 2) = N3.frac (794234700453562369) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (501010206069163961337282631112539017386611743724689409 : Int) * (794234700453562369 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (397919690941519994041436453490440410902306664624459386717283312135249921 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G025082F04AtanP3 * (q11EdgeS000G025082F04AtanDown ^ 2)) = N3.frac (397919690941519994041436453490440410902306664624459386717283312135249921) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (397919690941519994041436453490440410902306664624459386717283312135249921 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (397919690941519994041436453490440410902306664624459386717283312135249921 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G025082F04AtanP3 * (q11EdgeS000G025082F04AtanDown ^ 2)) = q11EdgeS000G025082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082F04AtanDown ^ 2) 3 q11EdgeS000G025082F04AtanP3 q11EdgeS000G025082F04AtanP4 q11EdgeS000G025082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_2022b8dd8ee8957f : q11EdgeS000G025082F04AtanP5 = N3.frac (316041626539512247706685718165343694628952734708191752043143791012524732726689102575822849) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS000G025082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082F04AtanP5_exact : (q11EdgeS000G025082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G025082F04AtanP5 := by
  have hBridge1 : q11EdgeS000G025082F04AtanP5 = N3.frac (316041626539512247706685718165343694628952734708191752043143791012524732726689102575822849) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_2022b8dd8ee8957f
  have hBridge2 : q11EdgeS000G025082F04AtanP4 = N3.frac (397919690941519994041436453490440410902306664624459386717283312135249921) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_8450cdd25888859a
  have hBridge3 : q11EdgeS000G025082F04AtanDown = N3.frac (891198463) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (891198463 : Int) * (891198463 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (794234700453562369 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G025082F04AtanDown * q11EdgeS000G025082F04AtanDown) = N3.frac (794234700453562369) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082F04AtanDown ^ 2) = (q11EdgeS000G025082F04AtanDown * q11EdgeS000G025082F04AtanDown) := pow_two q11EdgeS000G025082F04AtanDown
  have hBridge10 : (q11EdgeS000G025082F04AtanDown ^ 2) = N3.frac (794234700453562369) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (397919690941519994041436453490440410902306664624459386717283312135249921 : Int) * (794234700453562369 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (316041626539512247706685718165343694628952734708191752043143791012524732726689102575822849 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G025082F04AtanP4 * (q11EdgeS000G025082F04AtanDown ^ 2)) = N3.frac (316041626539512247706685718165343694628952734708191752043143791012524732726689102575822849) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (316041626539512247706685718165343694628952734708191752043143791012524732726689102575822849 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (316041626539512247706685718165343694628952734708191752043143791012524732726689102575822849 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G025082F04AtanP4 * (q11EdgeS000G025082F04AtanDown ^ 2)) = q11EdgeS000G025082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082F04AtanDown ^ 2) 4 q11EdgeS000G025082F04AtanP4 q11EdgeS000G025082F04AtanP5 q11EdgeS000G025082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_773e450cccd2abf9 : q11EdgeS000G025082F04AtanP6 = N3.frac (251011226585466137039519666535695491170057506400260642069736670674644165399043727824186826619434513516769281) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS000G025082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082F04AtanP6_exact : (q11EdgeS000G025082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G025082F04AtanP6 := by
  have hBridge1 : q11EdgeS000G025082F04AtanP6 = N3.frac (251011226585466137039519666535695491170057506400260642069736670674644165399043727824186826619434513516769281) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_773e450cccd2abf9
  have hBridge2 : q11EdgeS000G025082F04AtanP5 = N3.frac (316041626539512247706685718165343694628952734708191752043143791012524732726689102575822849) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_2022b8dd8ee8957f
  have hBridge3 : q11EdgeS000G025082F04AtanDown = N3.frac (891198463) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (891198463 : Int) * (891198463 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (794234700453562369 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G025082F04AtanDown * q11EdgeS000G025082F04AtanDown) = N3.frac (794234700453562369) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082F04AtanDown ^ 2) = (q11EdgeS000G025082F04AtanDown * q11EdgeS000G025082F04AtanDown) := pow_two q11EdgeS000G025082F04AtanDown
  have hBridge10 : (q11EdgeS000G025082F04AtanDown ^ 2) = N3.frac (794234700453562369) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (316041626539512247706685718165343694628952734708191752043143791012524732726689102575822849 : Int) * (794234700453562369 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (251011226585466137039519666535695491170057506400260642069736670674644165399043727824186826619434513516769281 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G025082F04AtanP5 * (q11EdgeS000G025082F04AtanDown ^ 2)) = N3.frac (251011226585466137039519666535695491170057506400260642069736670674644165399043727824186826619434513516769281) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (251011226585466137039519666535695491170057506400260642069736670674644165399043727824186826619434513516769281 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (251011226585466137039519666535695491170057506400260642069736670674644165399043727824186826619434513516769281 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G025082F04AtanP5 * (q11EdgeS000G025082F04AtanDown ^ 2)) = q11EdgeS000G025082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082F04AtanDown ^ 2) 5 q11EdgeS000G025082F04AtanP5 q11EdgeS000G025082F04AtanP6 q11EdgeS000G025082F04AtanP5_exact hBridge19
def q11EdgeS000G025082F04AtanSeries : QI := ⟨((1823614380038645271105805035323645320293114422264041208613817395535760528562943622825428481454818064855834491071260469029117233404280457401054839177 : Rat) / (45045 * 2 ^ 481)), ((1823614380294430039354989508630097396102926908081251320250267875980861914896424448845283551191063239363189226805703542974368933458030204157508402807 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS000G025082F04AtanShifted : QI := ⟨((1823614380038645271105805035323645320293114422264041208613817395535760528562943622825428481454818064855834491071260469029117233404280457401054839177 : Rat) / (45045 * 2 ^ 481)), ((1823614380294430039354989508630097396102926908081251320250267875980861914896424448845283551191063239363189226805703542974368933458030204157508402807 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS000G025082F04AtanPositive : QI := ⟨((8391275719928277364060935271087267322061463957526399553414610666461664274182468941749898056678358019825373794688312855031230218272411628800680990181545822467700389 : Rat) / (859165191650390625 * 2 ^ 481)), ((8391275719933156071367899689647224650408396425139191413500306057426335173406521143564227275914495573957655033623008919643698856524238627702805549665545750143256923 : Rat) / (859165191650390625 * 2 ^ 481))⟩
def q11EdgeS000G025082F04AtanValue : QI := ⟨((1719979338395 : Rat) / 1099511627776), ((1719979338397 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_65cc8c156aab9fc7 : q11EdgeS000G025082F04AtanSeries.lo = N3.frac (1823614380038645271105805035323645320293114422264041208613817395535760528562943622825428481454818064855834491071260469029117233404280457401054839177) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G025082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_de2d816f0a29b310 : q11EdgeS000G025082F04AtanSeries.hi = N3.frac (1823614380294430039354989508630097396102926908081251320250267875980861914896424448845283551191063239363189226805703542974368933458030204157508402807) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G025082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082F04AtanSeries_exact : atser q11EdgeS000G025082F04AtanRatio = q11EdgeS000G025082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G025082F04AtanRatio q11EdgeS000G025082F04AtanDown q11EdgeS000G025082F04AtanUp q11EdgeS000G025082F04AtanH0 q11EdgeS000G025082F04AtanP6 q11EdgeS000G025082F04AtanSeries
    q11EdgeS000G025082F04AtanDown_exact q11EdgeS000G025082F04AtanUp_exact q11EdgeS000G025082F04AtanH0_exact q11EdgeS000G025082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G025082F04AtanDown = N3.frac (891198463) (137438953472) := rfl
  have hBridge5 : q11EdgeS000G025082F04AtanUp = N3.frac (7129587705) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G025082F04AtanH0 = N3.frac (8332888062392320141065417559548393265513510137930646173440413578582331032129095214926065390031809242125735531087557) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_ce2126f4b5e4c50e
  have hBridge7 : q11EdgeS000G025082F04AtanP6 = N3.frac (251011226585466137039519666535695491170057506400260642069736670674644165399043727824186826619434513516769281) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_773e450cccd2abf9
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (891198463 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 891198463 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G025082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (891198463 : Int) * (8332888062392320141065417559548393265513510137930646173440413578582331032129095214926065390031809242125735531087557 : Int) * (((3465 * 2 ^ 407 : Nat) : Int) : Int) = (7426257033555083812721443311522739052345191140658709870366928003316903134790653273122764134233843917691650358049719516824891 : Int) * 137438953472 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G025082F04AtanDown * q11EdgeS000G025082F04AtanH0) = N3.frac (7426257033555083812721443311522739052345191140658709870366928003316903134790653273122764134233843917691650358049719516824891) (((3465 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (891198463 : Int) * (251011226585466137039519666535695491170057506400260642069736670674644165399043727824186826619434513516769281 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (223700819328712159468167297074884356366785321325524947011942459719980053275545551906705634108087524375297507952815103 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G025082F04AtanDown * q11EdgeS000G025082F04AtanP6) = N3.frac (223700819328712159468167297074884356366785321325524947011942459719980053275545551906705634108087524375297507952815103) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (223700819328712159468167297074884356366785321325524947011942459719980053275545551906705634108087524375297507952815103 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (223700819328712159468167297074884356366785321325524947011942459719980053275545551906705634108087524375297507952815103 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G025082F04AtanDown * q11EdgeS000G025082F04AtanP6) / (13 : Rat)) = N3.frac (223700819328712159468167297074884356366785321325524947011942459719980053275545551906705634108087524375297507952815103) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((7426257033555083812721443311522739052345191140658709870366928003316903134790653273122764134233843917691650358049719516824891 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (223700819328712159468167297074884356366785321325524947011942459719980053275545551906705634108087524375297507952815103 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (1823614380038645271105805035323645320293114422264041208613817395535760528562943622825428481454818064855834491071260469029117233404280457401054839177 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G025082F04AtanDown * q11EdgeS000G025082F04AtanH0) - ((q11EdgeS000G025082F04AtanDown * q11EdgeS000G025082F04AtanP6) / (13 : Rat))) = N3.frac (1823614380038645271105805035323645320293114422264041208613817395535760528562943622825428481454818064855834491071260469029117233404280457401054839177) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((7426257033555083812721443311522739052345191140658709870366928003316903134790653273122764134233843917691650358049719516824891 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (223700819328712159468167297074884356366785321325524947011942459719980053275545551906705634108087524375297507952815103 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (1823614380038645271105805036873891998241089687378440577342765985157582805348831505618189727314279834055365165784730513398163777325092187514063502967 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G025082F04AtanDown * q11EdgeS000G025082F04AtanH0) + ((q11EdgeS000G025082F04AtanDown * q11EdgeS000G025082F04AtanP6) / (13 : Rat))) = N3.frac (1823614380038645271105805036873891998241089687378440577342765985157582805348831505618189727314279834055365165784730513398163777325092187514063502967) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((7129587705 : Int) * 137438953472 - (891198463 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS000G025082F04AtanUp - q11EdgeS000G025082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1823614380038645271105805036873891998241089687378440577342765985157582805348831505618189727314279834055365165784730513398163777325092187514063502967 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 481 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (1823614380294430039354989508630097396102926908081251320250267875980861914896424448845283551191063239363189226805703542974368933458030204157508402807 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G025082F04AtanDown * q11EdgeS000G025082F04AtanH0) + ((q11EdgeS000G025082F04AtanDown * q11EdgeS000G025082F04AtanP6) / (13 : Rat))) + (q11EdgeS000G025082F04AtanUp - q11EdgeS000G025082F04AtanDown)) = N3.frac (1823614380294430039354989508630097396102926908081251320250267875980861914896424448845283551191063239363189226805703542974368933458030204157508402807) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G025082F04AtanSeries.lo = N3.frac (1823614380038645271105805035323645320293114422264041208613817395535760528562943622825428481454818064855834491071260469029117233404280457401054839177) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_65cc8c156aab9fc7
  have hBridge52 : q11EdgeS000G025082F04AtanSeries.hi = N3.frac (1823614380294430039354989508630097396102926908081251320250267875980861914896424448845283551191063239363189226805703542974368933458030204157508402807) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_de2d816f0a29b310
  have hInt53 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1823614380038645271105805035323645320293114422264041208613817395535760528562943622825428481454818064855834491071260469029117233404280457401054839177 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (1823614380038645271105805035323645320293114422264041208613817395535760528562943622825428481454818064855834491071260469029117233404280457401054839177 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G025082F04AtanDown * q11EdgeS000G025082F04AtanH0) - ((q11EdgeS000G025082F04AtanDown * q11EdgeS000G025082F04AtanP6) / (13 : Rat))) = q11EdgeS000G025082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1823614380294430039354989508630097396102926908081251320250267875980861914896424448845283551191063239363189226805703542974368933458030204157508402807 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (1823614380294430039354989508630097396102926908081251320250267875980861914896424448845283551191063239363189226805703542974368933458030204157508402807 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G025082F04AtanDown * q11EdgeS000G025082F04AtanH0) + ((q11EdgeS000G025082F04AtanDown * q11EdgeS000G025082F04AtanP6) / (13 : Rat))) + (q11EdgeS000G025082F04AtanUp - q11EdgeS000G025082F04AtanDown)) = q11EdgeS000G025082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_621e01037694b5e0 : q11EdgeS000G025082F04AtanShifted.lo = N3.frac (1823614380038645271105805035323645320293114422264041208613817395535760528562943622825428481454818064855834491071260469029117233404280457401054839177) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G025082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6f9c780e5ed11ad8 : q11EdgeS000G025082F04AtanShifted.hi = N3.frac (1823614380294430039354989508630097396102926908081251320250267875980861914896424448845283551191063239363189226805703542974368933458030204157508402807) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G025082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082F04AtanShifted_exact : atanS q11EdgeS000G025082F04AtanReduced = q11EdgeS000G025082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G025082F04AtanReduced q11EdgeS000G025082F04AtanRatio q11EdgeS000G025082F04AtanIndex q11EdgeS000G025082F04AtanSeries q11EdgeS000G025082F04AtanShifted
    q11EdgeS000G025082F04AtanIndex_exact q11EdgeS000G025082F04AtanRatio_exact q11EdgeS000G025082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G025082F04AtanSeries.lo = N3.frac (1823614380038645271105805035323645320293114422264041208613817395535760528562943622825428481454818064855834491071260469029117233404280457401054839177) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_65cc8c156aab9fc7
  have hBridge5 : q11EdgeS000G025082F04AtanSeries.hi = N3.frac (1823614380294430039354989508630097396102926908081251320250267875980861914896424448845283551191063239363189226805703542974368933458030204157508402807) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_de2d816f0a29b310
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (1823614380038645271105805035323645320293114422264041208613817395535760528562943622825428481454818064855834491071260469029117233404280457401054839177 : Int) * 1) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (1823614380038645271105805035323645320293114422264041208613817395535760528562943622825428481454818064855834491071260469029117233404280457401054839177 : Int) * 1 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G025082F04AtanSeries.lo) = N3.frac (1823614380038645271105805035323645320293114422264041208613817395535760528562943622825428481454818064855834491071260469029117233404280457401054839177) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (1823614380294430039354989508630097396102926908081251320250267875980861914896424448845283551191063239363189226805703542974368933458030204157508402807 : Int) * 1) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (1823614380294430039354989508630097396102926908081251320250267875980861914896424448845283551191063239363189226805703542974368933458030204157508402807 : Int) * 1 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G025082F04AtanSeries.hi) = N3.frac (1823614380294430039354989508630097396102926908081251320250267875980861914896424448845283551191063239363189226805703542974368933458030204157508402807) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G025082F04AtanShifted.lo = N3.frac (1823614380038645271105805035323645320293114422264041208613817395535760528562943622825428481454818064855834491071260469029117233404280457401054839177) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_621e01037694b5e0
  have hBridge17 : q11EdgeS000G025082F04AtanShifted.hi = N3.frac (1823614380294430039354989508630097396102926908081251320250267875980861914896424448845283551191063239363189226805703542974368933458030204157508402807) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_6f9c780e5ed11ad8
  have hInt18 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (1823614380038645271105805035323645320293114422264041208613817395535760528562943622825428481454818064855834491071260469029117233404280457401054839177 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (1823614380038645271105805035323645320293114422264041208613817395535760528562943622825428481454818064855834491071260469029117233404280457401054839177 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G025082F04AtanSeries.lo) = q11EdgeS000G025082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (1823614380294430039354989508630097396102926908081251320250267875980861914896424448845283551191063239363189226805703542974368933458030204157508402807 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (1823614380294430039354989508630097396102926908081251320250267875980861914896424448845283551191063239363189226805703542974368933458030204157508402807 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G025082F04AtanSeries.hi) = q11EdgeS000G025082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G025082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_6165438560c19cd0 : q11EdgeS000G025082F04AtanPositive.lo = N3.frac (8391275719928277364060935271087267322061463957526399553414610666461664274182468941749898056678358019825373794688312855031230218272411628800680990181545822467700389) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G025082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8771b90aa52ce389 : q11EdgeS000G025082F04AtanPositive.hi = N3.frac (8391275719933156071367899689647224650408396425139191413500306057426335173406521143564227275914495573957655033623008919643698856524238627702805549665545750143256923) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G025082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082F04AtanPositive_exact : atanP q11EdgeS000G025082F04AtanMagnitude = q11EdgeS000G025082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G025082F04AtanMagnitude q11EdgeS000G025082F04AtanReduced q11EdgeS000G025082F04AtanShifted q11EdgeS000G025082F04AtanPositive
    q11EdgeS000G025082F04AtanReduced_exact q11EdgeS000G025082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G025082F04AtanMagnitude = N3.frac (34540321665483440330749) (223970576050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (223970576050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 223970576049999999999 rfl
  have hInt7 : (1 : Int) * 223970576050000000000 < (34540321665483440330749 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34316351089433440330748 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G025082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G025082F04AtanShifted.lo = N3.frac (1823614380038645271105805035323645320293114422264041208613817395535760528562943622825428481454818064855834491071260469029117233404280457401054839177) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_621e01037694b5e0
  have hBridge24 : q11EdgeS000G025082F04AtanShifted.hi = N3.frac (1823614380294430039354989508630097396102926908081251320250267875980861914896424448845283551191063239363189226805703542974368933458030204157508402807) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_6f9c780e5ed11ad8
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) - (1823614380294430039354989508630097396102926908081251320250267875980861914896424448845283551191063239363189226805703542974368933458030204157508402807 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8391275719928277364060935271087267322061463957526399553414610666461664274182468941749898056678358019825373794688312855031230218272411628800680990181545822467700389 : Int) * 100000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G025082F04AtanShifted.hi) = N3.frac (8391275719928277364060935271087267322061463957526399553414610666461664274182468941749898056678358019825373794688312855031230218272411628800680990181545822467700389) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) - (1823614380038645271105805035323645320293114422264041208613817395535760528562943622825428481454818064855834491071260469029117233404280457401054839177 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8391275719933156071367899689647224650408396425139191413500306057426335173406521143564227275914495573957655033623008919643698856524238627702805549665545750143256923 : Int) * 200000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G025082F04AtanShifted.lo) = N3.frac (8391275719933156071367899689647224650408396425139191413500306057426335173406521143564227275914495573957655033623008919643698856524238627702805549665545750143256923) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G025082F04AtanPositive.lo = N3.frac (8391275719928277364060935271087267322061463957526399553414610666461664274182468941749898056678358019825373794688312855031230218272411628800680990181545822467700389) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_6165438560c19cd0
  have hBridge46 : q11EdgeS000G025082F04AtanPositive.hi = N3.frac (8391275719933156071367899689647224650408396425139191413500306057426335173406521143564227275914495573957655033623008919643698856524238627702805549665545750143256923) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_8771b90aa52ce389
  have hInt47 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (8391275719928277364060935271087267322061463957526399553414610666461664274182468941749898056678358019825373794688312855031230218272411628800680990181545822467700389 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8391275719928277364060935271087267322061463957526399553414610666461664274182468941749898056678358019825373794688312855031230218272411628800680990181545822467700389 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G025082F04AtanShifted.hi) = q11EdgeS000G025082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (8391275719933156071367899689647224650408396425139191413500306057426335173406521143564227275914495573957655033623008919643698856524238627702805549665545750143256923 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8391275719933156071367899689647224650408396425139191413500306057426335173406521143564227275914495573957655033623008919643698856524238627702805549665545750143256923 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G025082F04AtanShifted.lo) = q11EdgeS000G025082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G025082F04AtanValue_exact : atanI q11EdgeS000G025082F04AtanArgument = q11EdgeS000G025082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G025082F04AtanArgument q11EdgeS000G025082F04AtanMagnitude q11EdgeS000G025082F04AtanPositive q11EdgeS000G025082F04AtanValue
    q11EdgeS000G025082F04AtanMagnitude_exact q11EdgeS000G025082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G025082F04AtanArgument = N3.frac (34540321665483440330749) (223970576050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (223970576050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 223970576049999999999 rfl
  have hInt7 : (0 : Int) * 223970576050000000000 ≤ (34540321665483440330749 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34540321665483440330749 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G025082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G025082F04AtanPositive.lo = N3.frac (8391275719928277364060935271087267322061463957526399553414610666461664274182468941749898056678358019825373794688312855031230218272411628800680990181545822467700389) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_6165438560c19cd0
  have hBridge10 : q11EdgeS000G025082F04AtanPositive.hi = N3.frac (8391275719933156071367899689647224650408396425139191413500306057426335173406521143564227275914495573957655033623008919643698856524238627702805549665545750143256923) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_8771b90aa52ce389
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1719979338395 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) ≤ (8391275719928277364060935271087267322061463957526399553414610666461664274182468941749898056678358019825373794688312855031230218272411628800680990181545822467700389 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4717711937130760831491699979899382706555973442025606468162879839277075095333996266246628345753275776830125292502779613932575546406907752852585017393967892858404864 rfl
  have hInt13 : (8391275719928277364060935271087267322061463957526399553414610666461664274182468941749898056678358019825373794688312855031230218272411628800680990181545822467700389 : Int) * 1099511627776 < ((1719979338395 : Int)+1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 646483445902376301632996645468093804157436109073927585275334472182461265411866403061812374327862675352431016715198342012456728391429833039971782606032107141595135 rfl
  have hBridge14 : (rdn q11EdgeS000G025082F04AtanPositive.lo) = N3.frac (1719979338395) 1099511627776 := root129_rdn_cert (1719979338395 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1719979338397 : Int)-1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) < (8391275719933156071367899689647224650408396425139191413500306057426335173406521143564227275914495573957655033623008919643698856524238627702805549665545750143256923 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4717711966620736850539071298367730917127742853631854587190688841792830482258113960822961092699997573961227149161464728003945840428509469919727323411404597911093247 rfl
  have hInt17 : (8391275719933156071367899689647224650408396425139191413500306057426335173406521143564227275914495573957655033623008919643698856524238627702805549665545750143256923 : Int) * 1099511627776 ≤ (1719979338397 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 646483416412400282585625326999745593585666697467679466247525469666705878487748708485479627381140878221329160056513227941086434369828115972829476588595402088906752 rfl
  have hBridge18 : (rup q11EdgeS000G025082F04AtanPositive.hi) = N3.frac (1719979338397) 1099511627776 := root129_rup_cert (1719979338397 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G025082F04AtanValue.lo = N3.frac (1719979338395) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G025082F04AtanValue.hi = N3.frac (1719979338397) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1719979338395 : Int) * 1099511627776 = (1719979338395 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G025082F04AtanPositive.lo) = q11EdgeS000G025082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1719979338397 : Int) * 1099511627776 = (1719979338397 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G025082F04AtanPositive.hi) = q11EdgeS000G025082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G025082F04 : EV := ⟨⟨((3577900576331 : Rat) / 549755813888), ((1788950288221 : Rat) / 274877906944)⟩, ⟨((4249234090877 : Rat) / 2199023255552), ((4249234090941 : Rat) / 2199023255552)⟩, ⟨((1719979338395 : Rat) / 1099511627776), ((1719979338397 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G025082F04AtU_exact : edge q11EdgeS000G025082F04U q11EdgeS000G025082Y = q11EdgeS000G025082F04 := by
  refine q11Edge082_exact q11EdgeS000G025082F04U q11EdgeS000G025082Y q11EdgeS000G025082F04LogArgument q11EdgeS000G025082F04AtanArgument q11EdgeS000G025082F04LogValue q11EdgeS000G025082F04AtanValue q11EdgeS000G025082F04
    q11EdgeS000G025082F04LogArgument_exact q11EdgeS000G025082F04AtanArgument_exact q11EdgeS000G025082F04LogValue_exact q11EdgeS000G025082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G025082F04U = N3.frac (34540321665483440330749) (5001913114507205005000) := rfl
  have hBridge5 : q11EdgeS000G025082Y = N3.frac (44794115210000000) (1000382622901441001) := rfl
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
  have hInt17 : 0 < (5001913114507205005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5001913114507205004999 rfl
  have hInt18 : (0 : Int) * 5001913114507205005000 ≤ (34540321665483440330749 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34540321665483440330749 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G025082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000382622901441001 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000382622901441000 rfl
  have hInt22 : (0 : Int) * 1000382622901441001 ≤ (44794115210000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44794115210000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G025082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G025082F04LogValue.lo = N3.frac (4249234090877) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G025082F04LogValue.hi = N3.frac (4249234090941) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (4249234090877 : Int) * (2199023255552 : Int) = (4249234090877 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082F04LogValue.lo) = N3.frac (4249234090877) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (4249234090941 : Int) * (2199023255552 : Int) = (4249234090941 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082F04LogValue.hi) = N3.frac (4249234090941) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G025082F04AtanValue.lo = N3.frac (1719979338395) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G025082F04AtanValue.hi = N3.frac (1719979338397) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((4249234090877 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2050210835325 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082F04LogValue.lo) - (1 : Rat)) = N3.frac (2050210835325) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5001913114507205005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (439972930442075108410214737510400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (34540321665483440330749 : Int) * (2050210835325 : Int) * (439972930442075108410214737510400 : Int) = (2832597669367399976818388062916337 : Int) * 5001913114507205005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G025082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082F04LogValue.lo) - (1 : Rat))) = N3.frac (2832597669367399976818388062916337) (439972930442075108410214737510400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000382622901441001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8593221297696779461137006592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (44794115210000000 : Int) * (1719979338395 : Int) * (8593221297696779461137006592 : Int) = (601913692522540675687109375 : Int) * 1000382622901441001 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G025082Y * q11EdgeS000G025082F04AtanValue.lo) = N3.frac (601913692522540675687109375) (8593221297696779461137006592) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (439972930442075108410214737510400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8593221297696779461137006592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (439972930442075108410214737510400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((2832597669367399976818388062916337 : Int) * 8593221297696779461137006592 + (601913692522540675687109375 : Int) * 439972930442075108410214737510400) * (439972930442075108410214737510400 : Int) = (2863415650424554059413568062916337 : Int) * 439972930442075108410214737510400 * 8593221297696779461137006592 := rfl
  have hBridge57 : ((q11EdgeS000G025082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G025082Y * q11EdgeS000G025082F04AtanValue.lo)) = N3.frac (2863415650424554059413568062916337) (439972930442075108410214737510400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((4249234090941 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2050210835389 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082F04LogValue.hi) - (1 : Rat)) = N3.frac (2050210835389) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5001913114507205005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (10999323261051877710255368437760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (34540321665483440330749 : Int) * (2050210835389 : Int) * (10999323261051877710255368437760000 : Int) = (70814941736395580007050641754076361 : Int) * 5001913114507205005000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G025082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082F04LogValue.hi) - (1 : Rat))) = N3.frac (70814941736395580007050641754076361) (10999323261051877710255368437760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000382622901441001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8593221297696779461137006592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (44794115210000000 : Int) * (1719979338397 : Int) * (8593221297696779461137006592 : Int) = (601913692523240583737265625 : Int) * 1000382622901441001 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G025082Y * q11EdgeS000G025082F04AtanValue.hi) = N3.frac (601913692523240583737265625) (8593221297696779461137006592) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (10999323261051877710255368437760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8593221297696779461137006592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (10999323261051877710255368437760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((70814941736395580007050641754076361 : Int) * 8593221297696779461137006592 + (601913692523240583737265625 : Int) * 10999323261051877710255368437760000) * (10999323261051877710255368437760000 : Int) = (71585391262825327954234341754076361 : Int) * 10999323261051877710255368437760000 * 8593221297696779461137006592 := rfl
  have hBridge77 : ((q11EdgeS000G025082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G025082Y * q11EdgeS000G025082F04AtanValue.hi)) = N3.frac (71585391262825327954234341754076361) (10999323261051877710255368437760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (439972930442075108410214737510400 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7155801152662 : Int) * 439972930442075108410214737510400 ≤ (2863415650424554059413568062916337 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 96209359727607825448788360691712 rfl
  have hInt80 : (2863415650424554059413568062916337 : Int) * 1099511627776 < ((7155801152662 : Int)+1) * 439972930442075108410214737510400 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 343763570714467282961426376818687 rfl
  have hBridge81 : (rdn ((q11EdgeS000G025082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G025082Y * q11EdgeS000G025082F04AtanValue.lo))) = N3.frac (7155801152662) 1099511627776 := root129_rdn_cert (7155801152662 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (10999323261051877710255368437760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7155801152884 : Int)-1) * 10999323261051877710255368437760000 < (71585391262825327954234341754076361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3098885403941434521444136450523135 rfl
  have hInt84 : (71585391262825327954234341754076361 : Int) * 1099511627776 ≤ (7155801152884 : Int) * 10999323261051877710255368437760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7900437857110443188811231987236864 rfl
  have hBridge85 : (rup ((q11EdgeS000G025082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G025082Y * q11EdgeS000G025082F04AtanValue.hi))) = N3.frac (7155801152884) 1099511627776 := root129_rup_cert (7155801152884 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G025082F04.g.lo = N3.frac (3577900576331) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7155801152662 : Int) * 549755813888 = (3577900576331 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G025082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G025082Y * q11EdgeS000G025082F04AtanValue.lo))) = q11EdgeS000G025082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G025082F04.g.hi = N3.frac (1788950288221) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7155801152884 : Int) * 274877906944 = (1788950288221 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G025082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G025082Y * q11EdgeS000G025082F04AtanValue.hi))) = q11EdgeS000G025082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G025082F04.l.lo = N3.frac (4249234090877) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4249234090877 : Int) * 2199023255552 = (4249234090877 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082F04LogValue.lo) = q11EdgeS000G025082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G025082F04.l.hi = N3.frac (4249234090941) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (4249234090941 : Int) * 2199023255552 = (4249234090941 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082F04LogValue.hi) = q11EdgeS000G025082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G025082F04.a.lo = N3.frac (1719979338395) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1719979338395 : Int) * 1099511627776 = (1719979338395 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G025082F04AtanValue.lo = q11EdgeS000G025082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G025082F04.a.hi = N3.frac (1719979338397) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1719979338397 : Int) * 1099511627776 = (1719979338397 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G025082F04AtanValue.hi = q11EdgeS000G025082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G025082F04_exact : edge (q11EdgeS000G025082X + frequencyEdge 4) q11EdgeS000G025082Y = q11EdgeS000G025082F04 := by
  rw [q11EdgeS000G025082F04U_exact]
  exact q11EdgeS000G025082F04AtU_exact

end Li2Lean.P0.Q11Data
end
