/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G033.Coordinates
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
def q11EdgeS002G033082F01U : Rat := ((74704763161329401 : Rat) / 19218764272370000)
def q11EdgeS002G033082F01LogArgument : Rat := ((5595332813982216028139602603581301 : Rat) / 369360900156925575545416900000000)
def q11EdgeS002G033082F01AtanArgument : Rat := ((74704763161329401 : Rat) / 3811977832031250)
theorem q11EdgeS002G033082F01U_exact : q11EdgeS002G033082X + frequencyEdge 1 = q11EdgeS002G033082F01U := by
  have hBridge1 : q11EdgeS002G033082X = N3.frac (45876616752774401) (19218764272370000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((45876616752774401 : Int) * 2 + (3 : Int) * 19218764272370000) * (19218764272370000 : Int) = (74704763161329401 : Int) * 19218764272370000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G033082X + frequencyEdge 1) = N3.frac (74704763161329401) (19218764272370000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G033082F01U = N3.frac (74704763161329401) (19218764272370000) := rfl
  have hInt9 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (74704763161329401 : Int) * 19218764272370000 = (74704763161329401 : Int) * 19218764272370000 := rfl
  have hBridge12 : (q11EdgeS002G033082X + frequencyEdge 1) = q11EdgeS002G033082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G033082F01LogArgument_exact : q11EdgeS002G033082F01U ^ 2 + q11EdgeS002G033082Y ^ 2 = q11EdgeS002G033082F01LogArgument := by
  have hBridge1 : q11EdgeS002G033082F01U = N3.frac (74704763161329401) (19218764272370000) := rfl
  have hInt2 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (369360900156925575545416900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (74704763161329401 : Int) * (74704763161329401 : Int) * (369360900156925575545416900000000 : Int) = (5580801638990318359301101627018801 : Int) * 19218764272370000 * 19218764272370000 := rfl
  have hBridge6 : (q11EdgeS002G033082F01U * q11EdgeS002G033082F01U) = N3.frac (5580801638990318359301101627018801) (369360900156925575545416900000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082F01U ^ 2) = (q11EdgeS002G033082F01U * q11EdgeS002G033082F01U) := pow_two q11EdgeS002G033082F01U
  have hBridge8 : (q11EdgeS002G033082F01U ^ 2) = N3.frac (5580801638990318359301101627018801) (369360900156925575545416900000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082Y = N3.frac (3049582265625) (15375011417896) := rfl
  have hInt10 : (15375011417896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15375011417896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (236390976100432368349066816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3049582265625 : Int) * (3049582265625 : Int) * (236390976100432368349066816 : Int) = (9299951994814508056640625 : Int) * 15375011417896 * 15375011417896 := rfl
  have hBridge14 : (q11EdgeS002G033082Y * q11EdgeS002G033082Y) = N3.frac (9299951994814508056640625) (236390976100432368349066816) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G033082Y ^ 2) = (q11EdgeS002G033082Y * q11EdgeS002G033082Y) := pow_two q11EdgeS002G033082Y
  have hBridge16 : (q11EdgeS002G033082Y ^ 2) = N3.frac (9299951994814508056640625) (236390976100432368349066816) := hBridge15.trans hBridge14
  have hInt17 : (369360900156925575545416900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (236390976100432368349066816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (369360900156925575545416900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((5580801638990318359301101627018801 : Int) * 236390976100432368349066816 + (9299951994814508056640625 : Int) * 369360900156925575545416900000000) * (369360900156925575545416900000000 : Int) = (5595332813982216028139602603581301 : Int) * 369360900156925575545416900000000 * 236390976100432368349066816 := rfl
  have hBridge21 : ((q11EdgeS002G033082F01U ^ 2) + (q11EdgeS002G033082Y ^ 2)) = N3.frac (5595332813982216028139602603581301) (369360900156925575545416900000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G033082F01LogArgument = N3.frac (5595332813982216028139602603581301) (369360900156925575545416900000000) := rfl
  have hInt23 : (369360900156925575545416900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (369360900156925575545416900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5595332813982216028139602603581301 : Int) * 369360900156925575545416900000000 = (5595332813982216028139602603581301 : Int) * 369360900156925575545416900000000 := rfl
  have hBridge26 : ((q11EdgeS002G033082F01U ^ 2) + (q11EdgeS002G033082Y ^ 2)) = q11EdgeS002G033082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G033082F01AtanArgument_exact : q11EdgeS002G033082F01U / q11EdgeS002G033082Y = q11EdgeS002G033082F01AtanArgument := by
  have hBridge1 : q11EdgeS002G033082F01U = N3.frac (74704763161329401) (19218764272370000) := rfl
  have hBridge2 : q11EdgeS002G033082Y = N3.frac (3049582265625) (15375011417896) := rfl
  have hInt3 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15375011417896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3811977832031250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3049582265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (74704763161329401 : Int) * 15375011417896 * (3811977832031250 : Int) = (74704763161329401 : Int) * 19218764272370000 * (3049582265625 : Int) := rfl
  have hBridge8 : (q11EdgeS002G033082F01U / q11EdgeS002G033082Y) = N3.frac (74704763161329401) (3811977832031250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G033082F01AtanArgument = N3.frac (74704763161329401) (3811977832031250) := rfl
  have hInt10 : (3811977832031250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3811977832031250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (74704763161329401 : Int) * 3811977832031250 = (74704763161329401 : Int) * 3811977832031250 := rfl
  have hBridge13 : (q11EdgeS002G033082F01U / q11EdgeS002G033082Y) = q11EdgeS002G033082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G033082F01LogK : Int := 4
def q11EdgeS002G033082F01LogDown : Rat := ((1041009871313 : Rat) / 1099511627776)
def q11EdgeS002G033082F01LogUp : Rat := ((520504935657 : Rat) / 549755813888)
def q11EdgeS002G033082F01LogY : Rat := ((-58501756463 : Rat) / 2140521499089)
theorem q11EdgeS002G033082F01LogK_exact : logRed q11EdgeS002G033082F01LogArgument = q11EdgeS002G033082F01LogK := by
  have hBridge1 : q11EdgeS002G033082F01LogArgument = N3.frac (5595332813982216028139602603581301) (369360900156925575545416900000000) := rfl
  have hInt2 : (369360900156925575545416900000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-38072941160509981567213390891299 : Int) * 5595332813982216028139602603581301 + (576755084010538281708280874861242 : Int) * 369360900156925575545416900000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G033082F01LogArgument.num = (5595332813982216028139602603581301 : Int) ∧ q11EdgeS002G033082F01LogArgument.den = (369360900156925575545416900000000 : Nat) := N3.canonical hInt2 (-38072941160509981567213390891299) (576755084010538281708280874861242) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 112 ≤ 5595332813982216028139602603581301 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (5595332813982216028139602603581301 : Nat) < 2 ^ (112 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 5595332813982216028139602603581301 = 112 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 108 ≤ 369360900156925575545416900000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (369360900156925575545416900000000 : Nat) < 2 ^ (108 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 369360900156925575545416900000000 = 108 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (369360900156925575545416900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5909774402510809208726670400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5595332813982216028139602603581301 : Int) * 1 * (5909774402510809208726670400000000 : Int) = (5595332813982216028139602603581301 : Int) * 369360900156925575545416900000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS002G033082F01LogArgument / pow2z (4 : Int)) = N3.frac (5595332813982216028139602603581301) (5909774402510809208726670400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (5909774402510809208726670400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5909774402510809208726670399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (5595332813982216028139602603581301 : Int) * 3 ≤ (4 : Int) * 5909774402510809208726670400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6853099168096588750487873789256097 rfl
  have hBridge42 : (q11EdgeS002G033082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (5909774402510809208726670400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5909774402510809208726670399999999 rfl
  have hInt45 : (2 : Int) * 5909774402510809208726670400000000 ≤ (5595332813982216028139602603581301 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4966449636925029666965467010743903 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G033082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (112 : Int) - 108 = 4 := rfl
  have he : (Nat.log2 q11EdgeS002G033082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G033082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 5595332813982216028139602603581301 : Int) - (Nat.log2 369360900156925575545416900000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G033082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS002G033082F01LogDown_exact : rdn (q11EdgeS002G033082F01LogArgument / pow2z q11EdgeS002G033082F01LogK) = q11EdgeS002G033082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G033082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS002G033082F01LogK]
  have hBridge8 : pow2z q11EdgeS002G033082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082F01LogArgument = N3.frac (5595332813982216028139602603581301) (369360900156925575545416900000000) := rfl
  have hInt10 : (369360900156925575545416900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5909774402510809208726670400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5595332813982216028139602603581301 : Int) * 1 * (5909774402510809208726670400000000 : Int) = (5595332813982216028139602603581301 : Int) * 369360900156925575545416900000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS002G033082F01LogArgument / pow2z q11EdgeS002G033082F01LogK) = N3.frac (5595332813982216028139602603581301) (5909774402510809208726670400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (5909774402510809208726670400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1041009871313 : Int) * 5909774402510809208726670400000000 ≤ (5595332813982216028139602603581301 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3413999347405369938477674465816576 rfl
  have hInt18 : (5595332813982216028139602603581301 : Int) * 1099511627776 < ((1041009871313 : Int)+1) * 5909774402510809208726670400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2495775055105439270248995934183423 rfl
  have hBridge19 : (rdn (q11EdgeS002G033082F01LogArgument / pow2z q11EdgeS002G033082F01LogK)) = N3.frac (1041009871313) 1099511627776 := root129_rdn_cert (1041009871313 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G033082F01LogDown = N3.frac (1041009871313) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1041009871313 : Int) * 1099511627776 = (1041009871313 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G033082F01LogArgument / pow2z q11EdgeS002G033082F01LogK)) = q11EdgeS002G033082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G033082F01LogUp_exact : rup (q11EdgeS002G033082F01LogArgument / pow2z q11EdgeS002G033082F01LogK) = q11EdgeS002G033082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G033082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS002G033082F01LogK]
  have hBridge8 : pow2z q11EdgeS002G033082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082F01LogArgument = N3.frac (5595332813982216028139602603581301) (369360900156925575545416900000000) := rfl
  have hInt10 : (369360900156925575545416900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5909774402510809208726670400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5595332813982216028139602603581301 : Int) * 1 * (5909774402510809208726670400000000 : Int) = (5595332813982216028139602603581301 : Int) * 369360900156925575545416900000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS002G033082F01LogArgument / pow2z q11EdgeS002G033082F01LogK) = N3.frac (5595332813982216028139602603581301) (5909774402510809208726670400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (5909774402510809208726670400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1041009871314 : Int)-1) * 5909774402510809208726670400000000 < (5595332813982216028139602603581301 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3413999347405369938477674465816575 rfl
  have hInt18 : (5595332813982216028139602603581301 : Int) * 1099511627776 ≤ (1041009871314 : Int) * 5909774402510809208726670400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2495775055105439270248995934183424 rfl
  have hBridge19 : (rup (q11EdgeS002G033082F01LogArgument / pow2z q11EdgeS002G033082F01LogK)) = N3.frac (1041009871314) 1099511627776 := root129_rup_cert (1041009871314 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G033082F01LogUp = N3.frac (520504935657) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1041009871314 : Int) * 549755813888 = (520504935657 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G033082F01LogArgument / pow2z q11EdgeS002G033082F01LogK)) = q11EdgeS002G033082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G033082F01LogY_exact : logCoordinate q11EdgeS002G033082F01LogDown = q11EdgeS002G033082F01LogY := by
  have hBridge1 : q11EdgeS002G033082F01LogDown = N3.frac (1041009871313) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1041009871313 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-58501756463 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G033082F01LogDown - (1 : Rat)) = N3.frac (-58501756463) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1041009871313 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2140521499089 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G033082F01LogDown + (1 : Rat)) = N3.frac (2140521499089) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2140521499089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2140521499089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-58501756463 : Int) * 1099511627776 * (2140521499089 : Int) = (-58501756463 : Int) * 1099511627776 * (2140521499089 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G033082F01LogDown - (1 : Rat)) / (q11EdgeS002G033082F01LogDown + (1 : Rat))) = N3.frac (-58501756463) (2140521499089) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G033082F01LogDown = ((q11EdgeS002G033082F01LogDown - (1 : Rat)) / (q11EdgeS002G033082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G033082F01LogDown = N3.frac (-58501756463) (2140521499089) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G033082F01LogY = N3.frac (-58501756463) (2140521499089) := rfl
  have hInt23 : (2140521499089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2140521499089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-58501756463 : Int) * 2140521499089 = (-58501756463 : Int) * 2140521499089 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G033082F01LogDown = q11EdgeS002G033082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G033082F01LogH0 : Rat := ((777615377408237107525154490154045887923515782398916232428562124737943721024364231108568606515423930318274869031593736292091532 : Rat) / 777421722396620960046610948412141762769583701625168701634785533441699286619020929171005820661906945865225287480127747226036385)
def q11EdgeS002G033082F01LogH1 : Rat := ((56583646183975238718376701529926893277834930349386708043099184873980246398268049623241274671618065163 : Rat) / 169674853534504539218225312163817796839272086719818457009071542448519552655835931508941455781925981185)
def q11EdgeS002G033082F01LogH2 : Rat := ((7410373167783782465523877280540952837186563630300049750638004364557276747872 : Rat) / 37032096084482524947379243284633043869251588373669488655009772377456829829985)
def q11EdgeS002G033082F01LogH3 : Rat := ((231059300936644121759398437927552643789823801872375 : Rat) / 1616475407926569696368457774221633437906759920700557)
def q11EdgeS002G033082F01LogH4 : Rat := ((5603439696474191507395828 : Rat) / 50400155168684418106129131)
def q11EdgeS002G033082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G033082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G033082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G033082F01LogP1 : Rat := ((3422455509256162270369 : Rat) / 4581832288062219827829921)
def q11EdgeS002G033082F01LogP2 : Rat := ((11713201712837857027910282134402600655396161 : Rat) / 20993187115929476576213737327553681011776102866241)
def q11EdgeS002G033082F01LogP3 : Rat := ((40087911733130640152976516878872579508175511177285276992886653409 : Rat) / 96187262557097467395790242297748165894159969801738931571453954227160596961)
def q11EdgeS002G033082F01LogP4 : Rat := ((137199094365627707692161901357393763483629438503464776248996413388700566381327853537921 : Rat) / 440713905284427374592793018607318952829278147324203784439146863502648188716456964958289495537470081)
def q11EdgeS002G033082F01LogP5 : Rat := ((469557796376598639939351044818764141714424412459447662592162333480163120674583313050960004428000352396162849 : Rat) / 2019277201030184311809379086784783799401516108117321302947494892056361783426028387457157975745212846403182564883448694093601)
def q11EdgeS002G033082F01LogP6 : Rat := ((1607040667123273245131633518573626967487455431860217509467370202834817989620642942047195049197449982841479756485718285723691321281 : Rat) / 9251989478228004422228255644677541737195500515638721229282940342276556270441258537980267411213523325591855885511466565525736086329604399677882435521)
theorem q11EdgeS002G033082F01LogH6_exact : hsum (q11EdgeS002G033082F01LogY ^ 2) 6 0 = q11EdgeS002G033082F01LogH6 := by
  have hBridge1 : q11EdgeS002G033082F01LogY = N3.frac (-58501756463) (2140521499089) := rfl
  have hInt2 : (2140521499089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2140521499089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4581832288062219827829921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-58501756463 : Int) * (-58501756463 : Int) * (4581832288062219827829921 : Int) = (3422455509256162270369 : Int) * 2140521499089 * 2140521499089 := rfl
  have hBridge6 : (q11EdgeS002G033082F01LogY * q11EdgeS002G033082F01LogY) = N3.frac (3422455509256162270369) (4581832288062219827829921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082F01LogY ^ 2) = (q11EdgeS002G033082F01LogY * q11EdgeS002G033082F01LogY) := pow_two q11EdgeS002G033082F01LogY
  have hBridge8 : (q11EdgeS002G033082F01LogY ^ 2) = N3.frac (3422455509256162270369) (4581832288062219827829921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G033082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G033082F01LogH5_exact : hsum (q11EdgeS002G033082F01LogY ^ 2) 5 1 = q11EdgeS002G033082F01LogH5 := by
  have hBridge1 : q11EdgeS002G033082F01LogY = N3.frac (-58501756463) (2140521499089) := rfl
  have hInt2 : (2140521499089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2140521499089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4581832288062219827829921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-58501756463 : Int) * (-58501756463 : Int) * (4581832288062219827829921 : Int) = (3422455509256162270369 : Int) * 2140521499089 * 2140521499089 := rfl
  have hBridge6 : (q11EdgeS002G033082F01LogY * q11EdgeS002G033082F01LogY) = N3.frac (3422455509256162270369) (4581832288062219827829921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082F01LogY ^ 2) = (q11EdgeS002G033082F01LogY * q11EdgeS002G033082F01LogY) := pow_two q11EdgeS002G033082F01LogY
  have hBridge8 : (q11EdgeS002G033082F01LogY ^ 2) = N3.frac (3422455509256162270369) (4581832288062219827829921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G033082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4581832288062219827829921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3422455509256162270369 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4581832288062219827829921 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G033082F01LogY ^ 2) * q11EdgeS002G033082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G033082F01LogY ^ 2) * q11EdgeS002G033082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G033082F01LogY ^ 2) * q11EdgeS002G033082F01LogH6)) = q11EdgeS002G033082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G033082F01LogY ^ 2) 5 0 q11EdgeS002G033082F01LogH6 q11EdgeS002G033082F01LogH5 q11EdgeS002G033082F01LogH6_exact hBridge32
theorem q11EdgeS002G033082F01LogH4_exact : hsum (q11EdgeS002G033082F01LogY ^ 2) 4 2 = q11EdgeS002G033082F01LogH4 := by
  have hBridge1 : q11EdgeS002G033082F01LogY = N3.frac (-58501756463) (2140521499089) := rfl
  have hInt2 : (2140521499089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2140521499089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4581832288062219827829921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-58501756463 : Int) * (-58501756463 : Int) * (4581832288062219827829921 : Int) = (3422455509256162270369 : Int) * 2140521499089 * 2140521499089 := rfl
  have hBridge6 : (q11EdgeS002G033082F01LogY * q11EdgeS002G033082F01LogY) = N3.frac (3422455509256162270369) (4581832288062219827829921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082F01LogY ^ 2) = (q11EdgeS002G033082F01LogY * q11EdgeS002G033082F01LogY) := pow_two q11EdgeS002G033082F01LogY
  have hBridge8 : (q11EdgeS002G033082F01LogY ^ 2) = N3.frac (3422455509256162270369) (4581832288062219827829921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082F01LogH4 = N3.frac (5603439696474191507395828) (50400155168684418106129131) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G033082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4581832288062219827829921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (50400155168684418106129131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3422455509256162270369 : Int) * (1 : Int) * (50400155168684418106129131 : Int) = (3422455509256162270369 : Int) * 4581832288062219827829921 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G033082F01LogY ^ 2) * q11EdgeS002G033082F01LogH5) = N3.frac (3422455509256162270369) (50400155168684418106129131) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50400155168684418106129131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (50400155168684418106129131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 50400155168684418106129131 + (3422455509256162270369 : Int) * 9) * (50400155168684418106129131 : Int) = (5603439696474191507395828 : Int) * 9 * 50400155168684418106129131 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G033082F01LogY ^ 2) * q11EdgeS002G033082F01LogH5)) = N3.frac (5603439696474191507395828) (50400155168684418106129131) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (50400155168684418106129131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (50400155168684418106129131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5603439696474191507395828 : Int) * 50400155168684418106129131 = (5603439696474191507395828 : Int) * 50400155168684418106129131 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G033082F01LogY ^ 2) * q11EdgeS002G033082F01LogH5)) = q11EdgeS002G033082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G033082F01LogY ^ 2) 4 1 q11EdgeS002G033082F01LogH5 q11EdgeS002G033082F01LogH4 q11EdgeS002G033082F01LogH5_exact hBridge32
theorem q11EdgeS002G033082F01LogH3_exact : hsum (q11EdgeS002G033082F01LogY ^ 2) 3 3 = q11EdgeS002G033082F01LogH3 := by
  have hBridge1 : q11EdgeS002G033082F01LogY = N3.frac (-58501756463) (2140521499089) := rfl
  have hInt2 : (2140521499089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2140521499089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4581832288062219827829921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-58501756463 : Int) * (-58501756463 : Int) * (4581832288062219827829921 : Int) = (3422455509256162270369 : Int) * 2140521499089 * 2140521499089 := rfl
  have hBridge6 : (q11EdgeS002G033082F01LogY * q11EdgeS002G033082F01LogY) = N3.frac (3422455509256162270369) (4581832288062219827829921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082F01LogY ^ 2) = (q11EdgeS002G033082F01LogY * q11EdgeS002G033082F01LogY) := pow_two q11EdgeS002G033082F01LogY
  have hBridge8 : (q11EdgeS002G033082F01LogY ^ 2) = N3.frac (3422455509256162270369) (4581832288062219827829921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082F01LogH3 = N3.frac (231059300936644121759398437927552643789823801872375) (1616475407926569696368457774221633437906759920700557) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G033082F01LogH4 = N3.frac (5603439696474191507395828) (50400155168684418106129131) := rfl
  have hInt19 : (4581832288062219827829921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (50400155168684418106129131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (230925058275224242338351110603090491129537131528651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3422455509256162270369 : Int) * (5603439696474191507395828 : Int) * (230925058275224242338351110603090491129537131528651 : Int) = (19177523059982774435332474923164665755238620532 : Int) * 4581832288062219827829921 * 50400155168684418106129131 := rfl
  have hBridge23 : ((q11EdgeS002G033082F01LogY ^ 2) * q11EdgeS002G033082F01LogH4) = N3.frac (19177523059982774435332474923164665755238620532) (230925058275224242338351110603090491129537131528651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (230925058275224242338351110603090491129537131528651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1616475407926569696368457774221633437906759920700557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 230925058275224242338351110603090491129537131528651 + (19177523059982774435332474923164665755238620532 : Int) * 7) * (1616475407926569696368457774221633437906759920700557 : Int) = (231059300936644121759398437927552643789823801872375 : Int) * 7 * 230925058275224242338351110603090491129537131528651 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G033082F01LogY ^ 2) * q11EdgeS002G033082F01LogH4)) = N3.frac (231059300936644121759398437927552643789823801872375) (1616475407926569696368457774221633437906759920700557) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1616475407926569696368457774221633437906759920700557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1616475407926569696368457774221633437906759920700557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (231059300936644121759398437927552643789823801872375 : Int) * 1616475407926569696368457774221633437906759920700557 = (231059300936644121759398437927552643789823801872375 : Int) * 1616475407926569696368457774221633437906759920700557 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G033082F01LogY ^ 2) * q11EdgeS002G033082F01LogH4)) = q11EdgeS002G033082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G033082F01LogY ^ 2) 3 2 q11EdgeS002G033082F01LogH4 q11EdgeS002G033082F01LogH3 q11EdgeS002G033082F01LogH4_exact hBridge32
theorem q11EdgeS002G033082F01LogH2_exact : hsum (q11EdgeS002G033082F01LogY ^ 2) 2 4 = q11EdgeS002G033082F01LogH2 := by
  have hBridge1 : q11EdgeS002G033082F01LogY = N3.frac (-58501756463) (2140521499089) := rfl
  have hInt2 : (2140521499089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2140521499089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4581832288062219827829921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-58501756463 : Int) * (-58501756463 : Int) * (4581832288062219827829921 : Int) = (3422455509256162270369 : Int) * 2140521499089 * 2140521499089 := rfl
  have hBridge6 : (q11EdgeS002G033082F01LogY * q11EdgeS002G033082F01LogY) = N3.frac (3422455509256162270369) (4581832288062219827829921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082F01LogY ^ 2) = (q11EdgeS002G033082F01LogY * q11EdgeS002G033082F01LogY) := pow_two q11EdgeS002G033082F01LogY
  have hBridge8 : (q11EdgeS002G033082F01LogY ^ 2) = N3.frac (3422455509256162270369) (4581832288062219827829921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082F01LogH2 = N3.frac (7410373167783782465523877280540952837186563630300049750638004364557276747872) (37032096084482524947379243284633043869251588373669488655009772377456829829985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G033082F01LogH3 = N3.frac (231059300936644121759398437927552643789823801872375) (1616475407926569696368457774221633437906759920700557) := rfl
  have hInt19 : (4581832288062219827829921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1616475407926569696368457774221633437906759920700557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7406419216896504989475848656926608773850317674733897731001954475491365965997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3422455509256162270369 : Int) * (231059300936644121759398437927552643789823801872375 : Int) * (7406419216896504989475848656926608773850317674733897731001954475491365965997 : Int) = (790790177455495209605724722868812667249191113230403927209977813182156375 : Int) * 4581832288062219827829921 * 1616475407926569696368457774221633437906759920700557 := rfl
  have hBridge23 : ((q11EdgeS002G033082F01LogY ^ 2) * q11EdgeS002G033082F01LogH3) = N3.frac (790790177455495209605724722868812667249191113230403927209977813182156375) (7406419216896504989475848656926608773850317674733897731001954475491365965997) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7406419216896504989475848656926608773850317674733897731001954475491365965997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (37032096084482524947379243284633043869251588373669488655009772377456829829985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7406419216896504989475848656926608773850317674733897731001954475491365965997 + (790790177455495209605724722868812667249191113230403927209977813182156375 : Int) * 5) * (37032096084482524947379243284633043869251588373669488655009772377456829829985 : Int) = (7410373167783782465523877280540952837186563630300049750638004364557276747872 : Int) * 5 * 7406419216896504989475848656926608773850317674733897731001954475491365965997 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G033082F01LogY ^ 2) * q11EdgeS002G033082F01LogH3)) = N3.frac (7410373167783782465523877280540952837186563630300049750638004364557276747872) (37032096084482524947379243284633043869251588373669488655009772377456829829985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (37032096084482524947379243284633043869251588373669488655009772377456829829985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (37032096084482524947379243284633043869251588373669488655009772377456829829985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7410373167783782465523877280540952837186563630300049750638004364557276747872 : Int) * 37032096084482524947379243284633043869251588373669488655009772377456829829985 = (7410373167783782465523877280540952837186563630300049750638004364557276747872 : Int) * 37032096084482524947379243284633043869251588373669488655009772377456829829985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G033082F01LogY ^ 2) * q11EdgeS002G033082F01LogH3)) = q11EdgeS002G033082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G033082F01LogY ^ 2) 2 3 q11EdgeS002G033082F01LogH3 q11EdgeS002G033082F01LogH2 q11EdgeS002G033082F01LogH3_exact hBridge32
theorem q11EdgeS002G033082F01LogH1_exact : hsum (q11EdgeS002G033082F01LogY ^ 2) 1 5 = q11EdgeS002G033082F01LogH1 := by
  have hBridge1 : q11EdgeS002G033082F01LogY = N3.frac (-58501756463) (2140521499089) := rfl
  have hInt2 : (2140521499089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2140521499089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4581832288062219827829921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-58501756463 : Int) * (-58501756463 : Int) * (4581832288062219827829921 : Int) = (3422455509256162270369 : Int) * 2140521499089 * 2140521499089 := rfl
  have hBridge6 : (q11EdgeS002G033082F01LogY * q11EdgeS002G033082F01LogY) = N3.frac (3422455509256162270369) (4581832288062219827829921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082F01LogY ^ 2) = (q11EdgeS002G033082F01LogY * q11EdgeS002G033082F01LogY) := pow_two q11EdgeS002G033082F01LogY
  have hBridge8 : (q11EdgeS002G033082F01LogY ^ 2) = N3.frac (3422455509256162270369) (4581832288062219827829921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082F01LogH1 = N3.frac (56583646183975238718376701529926893277834930349386708043099184873980246398268049623241274671618065163) (169674853534504539218225312163817796839272086719818457009071542448519552655835931508941455781925981185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G033082F01LogH2 = N3.frac (7410373167783782465523877280540952837186563630300049750638004364557276747872) (37032096084482524947379243284633043869251588373669488655009772377456829829985) := rfl
  have hInt19 : (4581832288062219827829921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (37032096084482524947379243284633043869251588373669488655009772377456829829985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (169674853534504539218225312163817796839272086719818457009071542448519552655835931508941455781925981185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3422455509256162270369 : Int) * (7410373167783782465523877280540952837186563630300049750638004364557276747872 : Int) * (169674853534504539218225312163817796839272086719818457009071542448519552655835931508941455781925981185 : Int) = (25361672473725645634930808654294331410901442780555706742004057807062179656072453594122744309404768 : Int) * 4581832288062219827829921 * 37032096084482524947379243284633043869251588373669488655009772377456829829985 := rfl
  have hBridge23 : ((q11EdgeS002G033082F01LogY ^ 2) * q11EdgeS002G033082F01LogH2) = N3.frac (25361672473725645634930808654294331410901442780555706742004057807062179656072453594122744309404768) (169674853534504539218225312163817796839272086719818457009071542448519552655835931508941455781925981185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (169674853534504539218225312163817796839272086719818457009071542448519552655835931508941455781925981185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (169674853534504539218225312163817796839272086719818457009071542448519552655835931508941455781925981185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 169674853534504539218225312163817796839272086719818457009071542448519552655835931508941455781925981185 + (25361672473725645634930808654294331410901442780555706742004057807062179656072453594122744309404768 : Int) * 3) * (169674853534504539218225312163817796839272086719818457009071542448519552655835931508941455781925981185 : Int) = (56583646183975238718376701529926893277834930349386708043099184873980246398268049623241274671618065163 : Int) * 3 * 169674853534504539218225312163817796839272086719818457009071542448519552655835931508941455781925981185 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G033082F01LogY ^ 2) * q11EdgeS002G033082F01LogH2)) = N3.frac (56583646183975238718376701529926893277834930349386708043099184873980246398268049623241274671618065163) (169674853534504539218225312163817796839272086719818457009071542448519552655835931508941455781925981185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (169674853534504539218225312163817796839272086719818457009071542448519552655835931508941455781925981185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (169674853534504539218225312163817796839272086719818457009071542448519552655835931508941455781925981185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (56583646183975238718376701529926893277834930349386708043099184873980246398268049623241274671618065163 : Int) * 169674853534504539218225312163817796839272086719818457009071542448519552655835931508941455781925981185 = (56583646183975238718376701529926893277834930349386708043099184873980246398268049623241274671618065163 : Int) * 169674853534504539218225312163817796839272086719818457009071542448519552655835931508941455781925981185 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G033082F01LogY ^ 2) * q11EdgeS002G033082F01LogH2)) = q11EdgeS002G033082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G033082F01LogY ^ 2) 1 4 q11EdgeS002G033082F01LogH2 q11EdgeS002G033082F01LogH1 q11EdgeS002G033082F01LogH2_exact hBridge32
theorem q11EdgeS002G033082F01LogH0_exact : hsum (q11EdgeS002G033082F01LogY ^ 2) 0 6 = q11EdgeS002G033082F01LogH0 := by
  have hBridge1 : q11EdgeS002G033082F01LogY = N3.frac (-58501756463) (2140521499089) := rfl
  have hInt2 : (2140521499089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2140521499089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4581832288062219827829921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-58501756463 : Int) * (-58501756463 : Int) * (4581832288062219827829921 : Int) = (3422455509256162270369 : Int) * 2140521499089 * 2140521499089 := rfl
  have hBridge6 : (q11EdgeS002G033082F01LogY * q11EdgeS002G033082F01LogY) = N3.frac (3422455509256162270369) (4581832288062219827829921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082F01LogY ^ 2) = (q11EdgeS002G033082F01LogY * q11EdgeS002G033082F01LogY) := pow_two q11EdgeS002G033082F01LogY
  have hBridge8 : (q11EdgeS002G033082F01LogY ^ 2) = N3.frac (3422455509256162270369) (4581832288062219827829921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082F01LogH0 = N3.frac (777615377408237107525154490154045887923515782398916232428562124737943721024364231108568606515423930318274869031593736292091532) (777421722396620960046610948412141762769583701625168701634785533441699286619020929171005820661906945865225287480127747226036385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G033082F01LogH1 = N3.frac (56583646183975238718376701529926893277834930349386708043099184873980246398268049623241274671618065163) (169674853534504539218225312163817796839272086719818457009071542448519552655835931508941455781925981185) := rfl
  have hInt19 : (4581832288062219827829921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (169674853534504539218225312163817796839272086719818457009071542448519552655835931508941455781925981185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (777421722396620960046610948412141762769583701625168701634785533441699286619020929171005820661906945865225287480127747226036385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3422455509256162270369 : Int) * (56583646183975238718376701529926893277834930349386708043099184873980246398268049623241274671618065163 : Int) * (777421722396620960046610948412141762769583701625168701634785533441699286619020929171005820661906945865225287480127747226036385 : Int) = (193655011616147478543541741904125153932080773747530793776591296244434405343301937562785853516984453049581551465989066055147 : Int) * 4581832288062219827829921 * 169674853534504539218225312163817796839272086719818457009071542448519552655835931508941455781925981185 := rfl
  have hBridge23 : ((q11EdgeS002G033082F01LogY ^ 2) * q11EdgeS002G033082F01LogH1) = N3.frac (193655011616147478543541741904125153932080773747530793776591296244434405343301937562785853516984453049581551465989066055147) (777421722396620960046610948412141762769583701625168701634785533441699286619020929171005820661906945865225287480127747226036385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (777421722396620960046610948412141762769583701625168701634785533441699286619020929171005820661906945865225287480127747226036385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (777421722396620960046610948412141762769583701625168701634785533441699286619020929171005820661906945865225287480127747226036385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 777421722396620960046610948412141762769583701625168701634785533441699286619020929171005820661906945865225287480127747226036385 + (193655011616147478543541741904125153932080773747530793776591296244434405343301937562785853516984453049581551465989066055147 : Int) * 1) * (777421722396620960046610948412141762769583701625168701634785533441699286619020929171005820661906945865225287480127747226036385 : Int) = (777615377408237107525154490154045887923515782398916232428562124737943721024364231108568606515423930318274869031593736292091532 : Int) * 1 * 777421722396620960046610948412141762769583701625168701634785533441699286619020929171005820661906945865225287480127747226036385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G033082F01LogY ^ 2) * q11EdgeS002G033082F01LogH1)) = N3.frac (777615377408237107525154490154045887923515782398916232428562124737943721024364231108568606515423930318274869031593736292091532) (777421722396620960046610948412141762769583701625168701634785533441699286619020929171005820661906945865225287480127747226036385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (777421722396620960046610948412141762769583701625168701634785533441699286619020929171005820661906945865225287480127747226036385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (777421722396620960046610948412141762769583701625168701634785533441699286619020929171005820661906945865225287480127747226036385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (777615377408237107525154490154045887923515782398916232428562124737943721024364231108568606515423930318274869031593736292091532 : Int) * 777421722396620960046610948412141762769583701625168701634785533441699286619020929171005820661906945865225287480127747226036385 = (777615377408237107525154490154045887923515782398916232428562124737943721024364231108568606515423930318274869031593736292091532 : Int) * 777421722396620960046610948412141762769583701625168701634785533441699286619020929171005820661906945865225287480127747226036385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G033082F01LogY ^ 2) * q11EdgeS002G033082F01LogH1)) = q11EdgeS002G033082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G033082F01LogY ^ 2) 0 5 q11EdgeS002G033082F01LogH1 q11EdgeS002G033082F01LogH0 q11EdgeS002G033082F01LogH1_exact hBridge32
theorem q11EdgeS002G033082F01LogP0_exact : (q11EdgeS002G033082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G033082F01LogP0 := by
  have hBridge1 : q11EdgeS002G033082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G033082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G033082F01LogP1_exact : (q11EdgeS002G033082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G033082F01LogP1 := by
  have hBridge1 : q11EdgeS002G033082F01LogP1 = N3.frac (3422455509256162270369) (4581832288062219827829921) := rfl
  have hBridge2 : q11EdgeS002G033082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G033082F01LogY = N3.frac (-58501756463) (2140521499089) := rfl
  have hInt4 : (2140521499089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2140521499089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4581832288062219827829921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-58501756463 : Int) * (-58501756463 : Int) * (4581832288062219827829921 : Int) = (3422455509256162270369 : Int) * 2140521499089 * 2140521499089 := rfl
  have hBridge8 : (q11EdgeS002G033082F01LogY * q11EdgeS002G033082F01LogY) = N3.frac (3422455509256162270369) (4581832288062219827829921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082F01LogY ^ 2) = (q11EdgeS002G033082F01LogY * q11EdgeS002G033082F01LogY) := pow_two q11EdgeS002G033082F01LogY
  have hBridge10 : (q11EdgeS002G033082F01LogY ^ 2) = N3.frac (3422455509256162270369) (4581832288062219827829921) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4581832288062219827829921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4581832288062219827829921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3422455509256162270369 : Int) * (4581832288062219827829921 : Int) = (3422455509256162270369 : Int) * 1 * 4581832288062219827829921 := rfl
  have hBridge15 : (q11EdgeS002G033082F01LogP0 * (q11EdgeS002G033082F01LogY ^ 2)) = N3.frac (3422455509256162270369) (4581832288062219827829921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4581832288062219827829921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4581832288062219827829921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3422455509256162270369 : Int) * 4581832288062219827829921 = (3422455509256162270369 : Int) * 4581832288062219827829921 := rfl
  have hBridge19 : (q11EdgeS002G033082F01LogP0 * (q11EdgeS002G033082F01LogY ^ 2)) = q11EdgeS002G033082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082F01LogY ^ 2) 0 q11EdgeS002G033082F01LogP0 q11EdgeS002G033082F01LogP1 q11EdgeS002G033082F01LogP0_exact hBridge19
theorem q11EdgeS002G033082F01LogP2_exact : (q11EdgeS002G033082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G033082F01LogP2 := by
  have hBridge1 : q11EdgeS002G033082F01LogP2 = N3.frac (11713201712837857027910282134402600655396161) (20993187115929476576213737327553681011776102866241) := rfl
  have hBridge2 : q11EdgeS002G033082F01LogP1 = N3.frac (3422455509256162270369) (4581832288062219827829921) := rfl
  have hBridge3 : q11EdgeS002G033082F01LogY = N3.frac (-58501756463) (2140521499089) := rfl
  have hInt4 : (2140521499089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2140521499089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4581832288062219827829921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-58501756463 : Int) * (-58501756463 : Int) * (4581832288062219827829921 : Int) = (3422455509256162270369 : Int) * 2140521499089 * 2140521499089 := rfl
  have hBridge8 : (q11EdgeS002G033082F01LogY * q11EdgeS002G033082F01LogY) = N3.frac (3422455509256162270369) (4581832288062219827829921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082F01LogY ^ 2) = (q11EdgeS002G033082F01LogY * q11EdgeS002G033082F01LogY) := pow_two q11EdgeS002G033082F01LogY
  have hBridge10 : (q11EdgeS002G033082F01LogY ^ 2) = N3.frac (3422455509256162270369) (4581832288062219827829921) := hBridge9.trans hBridge8
  have hInt11 : (4581832288062219827829921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4581832288062219827829921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (20993187115929476576213737327553681011776102866241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3422455509256162270369 : Int) * (3422455509256162270369 : Int) * (20993187115929476576213737327553681011776102866241 : Int) = (11713201712837857027910282134402600655396161 : Int) * 4581832288062219827829921 * 4581832288062219827829921 := rfl
  have hBridge15 : (q11EdgeS002G033082F01LogP1 * (q11EdgeS002G033082F01LogY ^ 2)) = N3.frac (11713201712837857027910282134402600655396161) (20993187115929476576213737327553681011776102866241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (20993187115929476576213737327553681011776102866241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (20993187115929476576213737327553681011776102866241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11713201712837857027910282134402600655396161 : Int) * 20993187115929476576213737327553681011776102866241 = (11713201712837857027910282134402600655396161 : Int) * 20993187115929476576213737327553681011776102866241 := rfl
  have hBridge19 : (q11EdgeS002G033082F01LogP1 * (q11EdgeS002G033082F01LogY ^ 2)) = q11EdgeS002G033082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082F01LogY ^ 2) 1 q11EdgeS002G033082F01LogP1 q11EdgeS002G033082F01LogP2 q11EdgeS002G033082F01LogP1_exact hBridge19
theorem q11EdgeS002G033082F01LogP3_exact : (q11EdgeS002G033082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G033082F01LogP3 := by
  have hBridge1 : q11EdgeS002G033082F01LogP3 = N3.frac (40087911733130640152976516878872579508175511177285276992886653409) (96187262557097467395790242297748165894159969801738931571453954227160596961) := rfl
  have hBridge2 : q11EdgeS002G033082F01LogP2 = N3.frac (11713201712837857027910282134402600655396161) (20993187115929476576213737327553681011776102866241) := rfl
  have hBridge3 : q11EdgeS002G033082F01LogY = N3.frac (-58501756463) (2140521499089) := rfl
  have hInt4 : (2140521499089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2140521499089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4581832288062219827829921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-58501756463 : Int) * (-58501756463 : Int) * (4581832288062219827829921 : Int) = (3422455509256162270369 : Int) * 2140521499089 * 2140521499089 := rfl
  have hBridge8 : (q11EdgeS002G033082F01LogY * q11EdgeS002G033082F01LogY) = N3.frac (3422455509256162270369) (4581832288062219827829921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082F01LogY ^ 2) = (q11EdgeS002G033082F01LogY * q11EdgeS002G033082F01LogY) := pow_two q11EdgeS002G033082F01LogY
  have hBridge10 : (q11EdgeS002G033082F01LogY ^ 2) = N3.frac (3422455509256162270369) (4581832288062219827829921) := hBridge9.trans hBridge8
  have hInt11 : (20993187115929476576213737327553681011776102866241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4581832288062219827829921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (96187262557097467395790242297748165894159969801738931571453954227160596961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11713201712837857027910282134402600655396161 : Int) * (3422455509256162270369 : Int) * (96187262557097467395790242297748165894159969801738931571453954227160596961 : Int) = (40087911733130640152976516878872579508175511177285276992886653409 : Int) * 20993187115929476576213737327553681011776102866241 * 4581832288062219827829921 := rfl
  have hBridge15 : (q11EdgeS002G033082F01LogP2 * (q11EdgeS002G033082F01LogY ^ 2)) = N3.frac (40087911733130640152976516878872579508175511177285276992886653409) (96187262557097467395790242297748165894159969801738931571453954227160596961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (96187262557097467395790242297748165894159969801738931571453954227160596961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (96187262557097467395790242297748165894159969801738931571453954227160596961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (40087911733130640152976516878872579508175511177285276992886653409 : Int) * 96187262557097467395790242297748165894159969801738931571453954227160596961 = (40087911733130640152976516878872579508175511177285276992886653409 : Int) * 96187262557097467395790242297748165894159969801738931571453954227160596961 := rfl
  have hBridge19 : (q11EdgeS002G033082F01LogP2 * (q11EdgeS002G033082F01LogY ^ 2)) = q11EdgeS002G033082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082F01LogY ^ 2) 2 q11EdgeS002G033082F01LogP2 q11EdgeS002G033082F01LogP3 q11EdgeS002G033082F01LogP2_exact hBridge19
theorem q11EdgeS002G033082F01LogP4_exact : (q11EdgeS002G033082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G033082F01LogP4 := by
  have hBridge1 : q11EdgeS002G033082F01LogP4 = N3.frac (137199094365627707692161901357393763483629438503464776248996413388700566381327853537921) (440713905284427374592793018607318952829278147324203784439146863502648188716456964958289495537470081) := rfl
  have hBridge2 : q11EdgeS002G033082F01LogP3 = N3.frac (40087911733130640152976516878872579508175511177285276992886653409) (96187262557097467395790242297748165894159969801738931571453954227160596961) := rfl
  have hBridge3 : q11EdgeS002G033082F01LogY = N3.frac (-58501756463) (2140521499089) := rfl
  have hInt4 : (2140521499089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2140521499089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4581832288062219827829921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-58501756463 : Int) * (-58501756463 : Int) * (4581832288062219827829921 : Int) = (3422455509256162270369 : Int) * 2140521499089 * 2140521499089 := rfl
  have hBridge8 : (q11EdgeS002G033082F01LogY * q11EdgeS002G033082F01LogY) = N3.frac (3422455509256162270369) (4581832288062219827829921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082F01LogY ^ 2) = (q11EdgeS002G033082F01LogY * q11EdgeS002G033082F01LogY) := pow_two q11EdgeS002G033082F01LogY
  have hBridge10 : (q11EdgeS002G033082F01LogY ^ 2) = N3.frac (3422455509256162270369) (4581832288062219827829921) := hBridge9.trans hBridge8
  have hInt11 : (96187262557097467395790242297748165894159969801738931571453954227160596961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4581832288062219827829921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (440713905284427374592793018607318952829278147324203784439146863502648188716456964958289495537470081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40087911733130640152976516878872579508175511177285276992886653409 : Int) * (3422455509256162270369 : Int) * (440713905284427374592793018607318952829278147324203784439146863502648188716456964958289495537470081 : Int) = (137199094365627707692161901357393763483629438503464776248996413388700566381327853537921 : Int) * 96187262557097467395790242297748165894159969801738931571453954227160596961 * 4581832288062219827829921 := rfl
  have hBridge15 : (q11EdgeS002G033082F01LogP3 * (q11EdgeS002G033082F01LogY ^ 2)) = N3.frac (137199094365627707692161901357393763483629438503464776248996413388700566381327853537921) (440713905284427374592793018607318952829278147324203784439146863502648188716456964958289495537470081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (440713905284427374592793018607318952829278147324203784439146863502648188716456964958289495537470081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (440713905284427374592793018607318952829278147324203784439146863502648188716456964958289495537470081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137199094365627707692161901357393763483629438503464776248996413388700566381327853537921 : Int) * 440713905284427374592793018607318952829278147324203784439146863502648188716456964958289495537470081 = (137199094365627707692161901357393763483629438503464776248996413388700566381327853537921 : Int) * 440713905284427374592793018607318952829278147324203784439146863502648188716456964958289495537470081 := rfl
  have hBridge19 : (q11EdgeS002G033082F01LogP3 * (q11EdgeS002G033082F01LogY ^ 2)) = q11EdgeS002G033082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082F01LogY ^ 2) 3 q11EdgeS002G033082F01LogP3 q11EdgeS002G033082F01LogP4 q11EdgeS002G033082F01LogP3_exact hBridge19
theorem q11EdgeS002G033082F01LogP5_exact : (q11EdgeS002G033082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G033082F01LogP5 := by
  have hBridge1 : q11EdgeS002G033082F01LogP5 = N3.frac (469557796376598639939351044818764141714424412459447662592162333480163120674583313050960004428000352396162849) (2019277201030184311809379086784783799401516108117321302947494892056361783426028387457157975745212846403182564883448694093601) := rfl
  have hBridge2 : q11EdgeS002G033082F01LogP4 = N3.frac (137199094365627707692161901357393763483629438503464776248996413388700566381327853537921) (440713905284427374592793018607318952829278147324203784439146863502648188716456964958289495537470081) := rfl
  have hBridge3 : q11EdgeS002G033082F01LogY = N3.frac (-58501756463) (2140521499089) := rfl
  have hInt4 : (2140521499089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2140521499089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4581832288062219827829921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-58501756463 : Int) * (-58501756463 : Int) * (4581832288062219827829921 : Int) = (3422455509256162270369 : Int) * 2140521499089 * 2140521499089 := rfl
  have hBridge8 : (q11EdgeS002G033082F01LogY * q11EdgeS002G033082F01LogY) = N3.frac (3422455509256162270369) (4581832288062219827829921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082F01LogY ^ 2) = (q11EdgeS002G033082F01LogY * q11EdgeS002G033082F01LogY) := pow_two q11EdgeS002G033082F01LogY
  have hBridge10 : (q11EdgeS002G033082F01LogY ^ 2) = N3.frac (3422455509256162270369) (4581832288062219827829921) := hBridge9.trans hBridge8
  have hInt11 : (440713905284427374592793018607318952829278147324203784439146863502648188716456964958289495537470081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4581832288062219827829921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2019277201030184311809379086784783799401516108117321302947494892056361783426028387457157975745212846403182564883448694093601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137199094365627707692161901357393763483629438503464776248996413388700566381327853537921 : Int) * (3422455509256162270369 : Int) * (2019277201030184311809379086784783799401516108117321302947494892056361783426028387457157975745212846403182564883448694093601 : Int) = (469557796376598639939351044818764141714424412459447662592162333480163120674583313050960004428000352396162849 : Int) * 440713905284427374592793018607318952829278147324203784439146863502648188716456964958289495537470081 * 4581832288062219827829921 := rfl
  have hBridge15 : (q11EdgeS002G033082F01LogP4 * (q11EdgeS002G033082F01LogY ^ 2)) = N3.frac (469557796376598639939351044818764141714424412459447662592162333480163120674583313050960004428000352396162849) (2019277201030184311809379086784783799401516108117321302947494892056361783426028387457157975745212846403182564883448694093601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2019277201030184311809379086784783799401516108117321302947494892056361783426028387457157975745212846403182564883448694093601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2019277201030184311809379086784783799401516108117321302947494892056361783426028387457157975745212846403182564883448694093601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (469557796376598639939351044818764141714424412459447662592162333480163120674583313050960004428000352396162849 : Int) * 2019277201030184311809379086784783799401516108117321302947494892056361783426028387457157975745212846403182564883448694093601 = (469557796376598639939351044818764141714424412459447662592162333480163120674583313050960004428000352396162849 : Int) * 2019277201030184311809379086784783799401516108117321302947494892056361783426028387457157975745212846403182564883448694093601 := rfl
  have hBridge19 : (q11EdgeS002G033082F01LogP4 * (q11EdgeS002G033082F01LogY ^ 2)) = q11EdgeS002G033082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082F01LogY ^ 2) 4 q11EdgeS002G033082F01LogP4 q11EdgeS002G033082F01LogP5 q11EdgeS002G033082F01LogP4_exact hBridge19
theorem q11EdgeS002G033082F01LogP6_exact : (q11EdgeS002G033082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G033082F01LogP6 := by
  have hBridge1 : q11EdgeS002G033082F01LogP6 = N3.frac (1607040667123273245131633518573626967487455431860217509467370202834817989620642942047195049197449982841479756485718285723691321281) (9251989478228004422228255644677541737195500515638721229282940342276556270441258537980267411213523325591855885511466565525736086329604399677882435521) := rfl
  have hBridge2 : q11EdgeS002G033082F01LogP5 = N3.frac (469557796376598639939351044818764141714424412459447662592162333480163120674583313050960004428000352396162849) (2019277201030184311809379086784783799401516108117321302947494892056361783426028387457157975745212846403182564883448694093601) := rfl
  have hBridge3 : q11EdgeS002G033082F01LogY = N3.frac (-58501756463) (2140521499089) := rfl
  have hInt4 : (2140521499089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2140521499089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4581832288062219827829921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-58501756463 : Int) * (-58501756463 : Int) * (4581832288062219827829921 : Int) = (3422455509256162270369 : Int) * 2140521499089 * 2140521499089 := rfl
  have hBridge8 : (q11EdgeS002G033082F01LogY * q11EdgeS002G033082F01LogY) = N3.frac (3422455509256162270369) (4581832288062219827829921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082F01LogY ^ 2) = (q11EdgeS002G033082F01LogY * q11EdgeS002G033082F01LogY) := pow_two q11EdgeS002G033082F01LogY
  have hBridge10 : (q11EdgeS002G033082F01LogY ^ 2) = N3.frac (3422455509256162270369) (4581832288062219827829921) := hBridge9.trans hBridge8
  have hInt11 : (2019277201030184311809379086784783799401516108117321302947494892056361783426028387457157975745212846403182564883448694093601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4581832288062219827829921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9251989478228004422228255644677541737195500515638721229282940342276556270441258537980267411213523325591855885511466565525736086329604399677882435521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (469557796376598639939351044818764141714424412459447662592162333480163120674583313050960004428000352396162849 : Int) * (3422455509256162270369 : Int) * (9251989478228004422228255644677541737195500515638721229282940342276556270441258537980267411213523325591855885511466565525736086329604399677882435521 : Int) = (1607040667123273245131633518573626967487455431860217509467370202834817989620642942047195049197449982841479756485718285723691321281 : Int) * 2019277201030184311809379086784783799401516108117321302947494892056361783426028387457157975745212846403182564883448694093601 * 4581832288062219827829921 := rfl
  have hBridge15 : (q11EdgeS002G033082F01LogP5 * (q11EdgeS002G033082F01LogY ^ 2)) = N3.frac (1607040667123273245131633518573626967487455431860217509467370202834817989620642942047195049197449982841479756485718285723691321281) (9251989478228004422228255644677541737195500515638721229282940342276556270441258537980267411213523325591855885511466565525736086329604399677882435521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9251989478228004422228255644677541737195500515638721229282940342276556270441258537980267411213523325591855885511466565525736086329604399677882435521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9251989478228004422228255644677541737195500515638721229282940342276556270441258537980267411213523325591855885511466565525736086329604399677882435521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1607040667123273245131633518573626967487455431860217509467370202834817989620642942047195049197449982841479756485718285723691321281 : Int) * 9251989478228004422228255644677541737195500515638721229282940342276556270441258537980267411213523325591855885511466565525736086329604399677882435521 = (1607040667123273245131633518573626967487455431860217509467370202834817989620642942047195049197449982841479756485718285723691321281 : Int) * 9251989478228004422228255644677541737195500515638721229282940342276556270441258537980267411213523325591855885511466565525736086329604399677882435521 := rfl
  have hBridge19 : (q11EdgeS002G033082F01LogP5 * (q11EdgeS002G033082F01LogY ^ 2)) = q11EdgeS002G033082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082F01LogY ^ 2) 5 q11EdgeS002G033082F01LogP5 q11EdgeS002G033082F01LogP6 q11EdgeS002G033082F01LogP5_exact hBridge19
def q11EdgeS002G033082F01LogPositive : QI := ⟨((1494188961513 : Rat) / 549755813888), ((747094480757 : Rat) / 274877906944)⟩
theorem q11EdgeS002G033082F01LogPositive_exact : logPos q11EdgeS002G033082F01LogArgument q11EdgeS002G033082F01LogK = q11EdgeS002G033082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G033082F01LogArgument q11EdgeS002G033082F01LogK q11EdgeS002G033082F01LogDown q11EdgeS002G033082F01LogUp q11EdgeS002G033082F01LogY q11EdgeS002G033082F01LogH0 q11EdgeS002G033082F01LogP6 q11EdgeS002G033082F01LogPositive
    q11EdgeS002G033082F01LogDown_exact q11EdgeS002G033082F01LogUp_exact q11EdgeS002G033082F01LogY_exact q11EdgeS002G033082F01LogH0_exact q11EdgeS002G033082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G033082F01LogDown = N3.frac (1041009871313) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G033082F01LogUp = N3.frac (520504935657) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G033082F01LogY = N3.frac (-58501756463) (2140521499089) := rfl
  have hBridge7 : q11EdgeS002G033082F01LogH0 = N3.frac (777615377408237107525154490154045887923515782398916232428562124737943721024364231108568606515423930318274869031593736292091532) (777421722396620960046610948412141762769583701625168701634785533441699286619020929171005820661906945865225287480127747226036385) := rfl
  have hBridge8 : q11EdgeS002G033082F01LogP6 = N3.frac (1607040667123273245131633518573626967487455431860217509467370202834817989620642942047195049197449982841479756485718285723691321281) (9251989478228004422228255644677541737195500515638721229282940342276556270441258537980267411213523325591855885511466565525736086329604399677882435521) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1041009871313 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1041009871312 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G033082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2140521499089 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2140521499088 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-58501756463 : Int) * 1 < (0 : Int) * 2140521499089 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 58501756462 rfl
  have hBridge16 : q11EdgeS002G033082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G033082F01LogY) = N3.frac (58501756463) (2140521499089) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-58501756463) (2140521499089))
  have hInt18 : (2140521499089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (777421722396620960046610948412141762769583701625168701634785533441699286619020929171005820661906945865225287480127747226036385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1664087910648767503227090042609117730252732313495167794795814895031636698577288557730587069277169746000853602511674028789499864151858353265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-58501756463 : Int) * (777615377408237107525154490154045887923515782398916232428562124737943721024364231108568606515423930318274869031593736292091532 : Int) * (1664087910648767503227090042609117730252732313495167794795814895031636698577288557730587069277169746000853602511674028789499864151858353265 : Int) = (-45491865431020519394596132629442923889428113072638299344673244466685011262767369137721729130892605824681998466379517413316183437968571316 : Int) * 2140521499089 * 777421722396620960046610948412141762769583701625168701634785533441699286619020929171005820661906945865225287480127747226036385 := rfl
  have hBridge22 : (q11EdgeS002G033082F01LogY * q11EdgeS002G033082F01LogH0) = N3.frac (-45491865431020519394596132629442923889428113072638299344673244466685011262767369137721729130892605824681998466379517413316183437968571316) (1664087910648767503227090042609117730252732313495167794795814895031636698577288557730587069277169746000853602511674028789499864151858353265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1664087910648767503227090042609117730252732313495167794795814895031636698577288557730587069277169746000853602511674028789499864151858353265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1664087910648767503227090042609117730252732313495167794795814895031636698577288557730587069277169746000853602511674028789499864151858353265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-45491865431020519394596132629442923889428113072638299344673244466685011262767369137721729130892605824681998466379517413316183437968571316 : Int) * (1664087910648767503227090042609117730252732313495167794795814895031636698577288557730587069277169746000853602511674028789499864151858353265 : Int) = (-90983730862041038789192265258885847778856226145276598689346488933370022525534738275443458261785211649363996932759034826632366875937142632 : Int) * 1 * 1664087910648767503227090042609117730252732313495167794795814895031636698577288557730587069277169746000853602511674028789499864151858353265 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G033082F01LogY * q11EdgeS002G033082F01LogH0)) = N3.frac (-90983730862041038789192265258885847778856226145276598689346488933370022525534738275443458261785211649363996932759034826632366875937142632) (1664087910648767503227090042609117730252732313495167794795814895031636698577288557730587069277169746000853602511674028789499864151858353265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2140521499089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9251989478228004422228255644677541737195500515638721229282940342276556270441258537980267411213523325591855885511466565525736086329604399677882435521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19804082387492262953208947086278697763313078034400668054039688345983568991025385625233342441351864157565347998224651968338050854920428729358830819598513302740369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (58501756463 : Int) * (1607040667123273245131633518573626967487455431860217509467370202834817989620642942047195049197449982841479756485718285723691321281 : Int) * (19804082387492262953208947086278697763313078034400668054039688345983568991025385625233342441351864157565347998224651968338050854920428729358830819598513302740369 : Int) = (94014701734182782186094524480962111986560336682252935797068488451305434245718115153124827420408522496815777448472035889033239386967751189103 : Int) * 2140521499089 * 9251989478228004422228255644677541737195500515638721229282940342276556270441258537980267411213523325591855885511466565525736086329604399677882435521 := rfl
  have hBridge32 : ((-q11EdgeS002G033082F01LogY) * q11EdgeS002G033082F01LogP6) = N3.frac (94014701734182782186094524480962111986560336682252935797068488451305434245718115153124827420408522496815777448472035889033239386967751189103) (19804082387492262953208947086278697763313078034400668054039688345983568991025385625233342441351864157565347998224651968338050854920428729358830819598513302740369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2140521499089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2140521499089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4581832288062219827829921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-58501756463 : Int) * (-58501756463 : Int) * (4581832288062219827829921 : Int) = (3422455509256162270369 : Int) * 2140521499089 * 2140521499089 := rfl
  have hBridge37 : (q11EdgeS002G033082F01LogY * q11EdgeS002G033082F01LogY) = N3.frac (3422455509256162270369) (4581832288062219827829921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G033082F01LogY ^ 2) = (q11EdgeS002G033082F01LogY * q11EdgeS002G033082F01LogY) := pow_two q11EdgeS002G033082F01LogY
  have hBridge39 : (q11EdgeS002G033082F01LogY ^ 2) = N3.frac (3422455509256162270369) (4581832288062219827829921) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4581832288062219827829921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4581832288062219827829921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4581832288062219827829921 - (3422455509256162270369 : Int) * 1) * (4581832288062219827829921 : Int) = (4578409832552963665559552 : Int) * 1 * 4581832288062219827829921 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G033082F01LogY ^ 2)) = N3.frac (4578409832552963665559552) (4581832288062219827829921) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (19804082387492262953208947086278697763313078034400668054039688345983568991025385625233342441351864157565347998224651968338050854920428729358830819598513302740369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4581832288062219827829921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (19789289486615155289201764947344347377263641711764757913546782241418190318831559170268466466800643048591244035054540922276559344501044701858288937787479900028928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4578409832552963665559552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (94014701734182782186094524480962111986560336682252935797068488451305434245718115153124827420408522496815777448472035889033239386967751189103 : Int) * 4581832288062219827829921 * (19789289486615155289201764947344347377263641711764757913546782241418190318831559170268466466800643048591244035054540922276559344501044701858288937787479900028928 : Int) = (94014701734182782186094524480962111986560336682252935797068488451305434245718115153124827420408522496815777448472035889033239386967751189103 : Int) * 19804082387492262953208947086278697763313078034400668054039688345983568991025385625233342441351864157565347998224651968338050854920428729358830819598513302740369 * (4578409832552963665559552 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G033082F01LogY) * q11EdgeS002G033082F01LogP6) / ((1 : Rat) - (q11EdgeS002G033082F01LogY ^ 2))) = N3.frac (94014701734182782186094524480962111986560336682252935797068488451305434245718115153124827420408522496815777448472035889033239386967751189103) (19789289486615155289201764947344347377263641711764757913546782241418190318831559170268466466800643048591244035054540922276559344501044701858288937787479900028928) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (19789289486615155289201764947344347377263641711764757913546782241418190318831559170268466466800643048591244035054540922276559344501044701858288937787479900028928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (9894644743307577644600882473672173688631820855882378956773391120709095159415779585134233233400321524295622017527270461138279672250522350929144468893739950014464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (94014701734182782186094524480962111986560336682252935797068488451305434245718115153124827420408522496815777448472035889033239386967751189103 : Int) * (9894644743307577644600882473672173688631820855882378956773391120709095159415779585134233233400321524295622017527270461138279672250522350929144468893739950014464 : Int) = (94014701734182782186094524480962111986560336682252935797068488451305434245718115153124827420408522496815777448472035889033239386967751189103 : Int) * 1 * 19789289486615155289201764947344347377263641711764757913546782241418190318831559170268466466800643048591244035054540922276559344501044701858288937787479900028928 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G033082F01LogY) * q11EdgeS002G033082F01LogP6) / ((1 : Rat) - (q11EdgeS002G033082F01LogY ^ 2)))) = N3.frac (94014701734182782186094524480962111986560336682252935797068488451305434245718115153124827420408522496815777448472035889033239386967751189103) (9894644743307577644600882473672173688631820855882378956773391120709095159415779585134233233400321524295622017527270461138279672250522350929144468893739950014464) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS002G033082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS002G033082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G033082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G033082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((520504935657 : Int) * 1099511627776 - (1041009871313 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G033082F01LogUp - q11EdgeS002G033082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1041009871313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1041009871313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1041009871313 : Int) = (1 : Int) * 1099511627776 * (1041009871313 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G033082F01LogUp - q11EdgeS002G033082F01LogDown) / q11EdgeS002G033082F01LogDown) = N3.frac (1) (1041009871313) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1664087910648767503227090042609117730252732313495167794795814895031636698577288557730587069277169746000853602511674028789499864151858353265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (9894644743307577644600882473672173688631820855882378956773391120709095159415779585134233233400321524295622017527270461138279672250522350929144468893739950014464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (3809438226173417393171339752363786870123251029514715898357755581473001636375075140276679794859123786853814476747999127538237673816451105107720620524089880755568640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-90983730862041038789192265258885847778856226145276598689346488933370022525534738275443458261785211649363996932759034826632366875937142632 : Int) * 9894644743307577644600882473672173688631820855882378956773391120709095159415779585134233233400321524295622017527270461138279672250522350929144468893739950014464 - (94014701734182782186094524480962111986560336682252935797068488451305434245718115153124827420408522496815777448472035889033239386967751189103 : Int) * 1664087910648767503227090042609117730252732313495167794795814895031636698577288557730587069277169746000853602511674028789499864151858353265) * (3809438226173417393171339752363786870123251029514715898357755581473001636375075140276679794859123786853814476747999127538237673816451105107720620524089880755568640 : Int) = (-208280403990560612488040256847775718921719646981429604121094633667296153457005943958919772820427499803883697625603909835722155130430831162772674500774007364815087 : Int) * 1664087910648767503227090042609117730252732313495167794795814895031636698577288557730587069277169746000853602511674028789499864151858353265 * 9894644743307577644600882473672173688631820855882378956773391120709095159415779585134233233400321524295622017527270461138279672250522350929144468893739950014464 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G033082F01LogY * q11EdgeS002G033082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G033082F01LogY) * q11EdgeS002G033082F01LogP6) / ((1 : Rat) - (q11EdgeS002G033082F01LogY ^ 2))))) = N3.frac (-208280403990560612488040256847775718921719646981429604121094633667296153457005943958919772820427499803883697625603909835722155130430831162772674500774007364815087) (3809438226173417393171339752363786870123251029514715898357755581473001636375075140276679794859123786853814476747999127538237673816451105107720620524089880755568640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G033082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (3809438226173417393171339752363786870123251029514715898357755581473001636375075140276679794859123786853814476747999127538237673816451105107720620524089880755568640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (363296339623777140919813132511500060093236067725631322704101141116428531301028741862934092985069636044866035151290810350250022298474417219898283054741848064000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-208280403990560612488040256847775718921719646981429604121094633667296153457005943958919772820427499803883697625603909835722155130430831162772674500774007364815087 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 3809438226173417393171339752363786870123251029514715898357755581473001636375075140276679794859123786853814476747999127538237673816451105107720620524089880755568640) * (363296339623777140919813132511500060093236067725631322704101141116428531301028741862934092985069636044866035151290810350250022298474417219898283054741848064000000000000000000000 : Int) = (987408166882226322241698139984332524852867350743053620554028567150585122396116609074761904927567833671377489910131108309185627135494137987764743436173909395602283227703367565377 : Int) * 3809438226173417393171339752363786870123251029514715898357755581473001636375075140276679794859123786853814476747999127538237673816451105107720620524089880755568640 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G033082F01LogY * q11EdgeS002G033082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G033082F01LogY) * q11EdgeS002G033082F01LogP6) / ((1 : Rat) - (q11EdgeS002G033082F01LogY ^ 2))))) + ((q11EdgeS002G033082F01LogK : Rat) * L2.lo)) = N3.frac (987408166882226322241698139984332524852867350743053620554028567150585122396116609074761904927567833671377489910131108309185627135494137987764743436173909395602283227703367565377) (363296339623777140919813132511500060093236067725631322704101141116428531301028741862934092985069636044866035151290810350250022298474417219898283054741848064000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1664087910648767503227090042609117730252732313495167794795814895031636698577288557730587069277169746000853602511674028789499864151858353265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (9894644743307577644600882473672173688631820855882378956773391120709095159415779585134233233400321524295622017527270461138279672250522350929144468893739950014464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1269812742057805797723779917454595623374417009838238632785918527157667212125025046758893264953041262284604825582666375846079224605483701702573540174696626918522880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-90983730862041038789192265258885847778856226145276598689346488933370022525534738275443458261785211649363996932759034826632366875937142632 : Int) * 9894644743307577644600882473672173688631820855882378956773391120709095159415779585134233233400321524295622017527270461138279672250522350929144468893739950014464 + (94014701734182782186094524480962111986560336682252935797068488451305434245718115153124827420408522496815777448472035889033239386967751189103 : Int) * 1664087910648767503227090042609117730252732313495167794795814895031636698577288557730587069277169746000853602511674028789499864151858353265) * (1269812742057805797723779917454595623374417009838238632785918527157667212125025046758893264953041262284604825582666375846079224605483701702573540174696626918522880 : Int) = (-69426801330186870805216312170818325546142287710362925963814391473987130964421069283804862817074850378659193503963115837724668831702454509405693390936279649735259 : Int) * 1664087910648767503227090042609117730252732313495167794795814895031636698577288557730587069277169746000853602511674028789499864151858353265 * 9894644743307577644600882473672173688631820855882378956773391120709095159415779585134233233400321524295622017527270461138279672250522350929144468893739950014464 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G033082F01LogY * q11EdgeS002G033082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G033082F01LogY) * q11EdgeS002G033082F01LogP6) / ((1 : Rat) - (q11EdgeS002G033082F01LogY ^ 2))))) = N3.frac (-69426801330186870805216312170818325546142287710362925963814391473987130964421069283804862817074850378659193503963115837724668831702454509405693390936279649735259) (1269812742057805797723779917454595623374417009838238632785918527157667212125025046758893264953041262284604825582666375846079224605483701702573540174696626918522880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1269812742057805797723779917454595623374417009838238632785918527157667212125025046758893264953041262284604825582666375846079224605483701702573540174696626918522880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1041009871313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1269812742057805797723779917454595623374417009838238632785918527157667212125025046758893264953041262284604825582666375846079224605483701702573540174696626918522880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-69426801330186870805216312170818325546142287710362925963814391473987130964421069283804862817074850378659193503963115837724668831702454509405693390936279649735259 : Int) * 1041009871313 + (1 : Int) * 1269812742057805797723779917454595623374417009838238632785918527157667212125025046758893264953041262284604825582666375846079224605483701702573540174696626918522880) * (1269812742057805797723779917454595623374417009838238632785918527157667212125025046758893264953041262284604825582666375846079224605483701702573540174696626918522880 : Int) = (-69426801328967081466949786036364066142323039554569989839892613958009665113228654989491414013438305620655834712536676497202612569411089921078666292500424320209499 : Int) * 1269812742057805797723779917454595623374417009838238632785918527157667212125025046758893264953041262284604825582666375846079224605483701702573540174696626918522880 * 1041009871313 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G033082F01LogY * q11EdgeS002G033082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G033082F01LogY) * q11EdgeS002G033082F01LogP6) / ((1 : Rat) - (q11EdgeS002G033082F01LogY ^ 2))))) + ((q11EdgeS002G033082F01LogUp - q11EdgeS002G033082F01LogDown) / q11EdgeS002G033082F01LogDown)) = N3.frac (-69426801328967081466949786036364066142323039554569989839892613958009665113228654989491414013438305620655834712536676497202612569411089921078666292500424320209499) (1269812742057805797723779917454595623374417009838238632785918527157667212125025046758893264953041262284604825582666375846079224605483701702573540174696626918522880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G033082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1269812742057805797723779917454595623374417009838238632785918527157667212125025046758893264953041262284604825582666375846079224605483701702573540174696626918522880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (121098779874592380306604377503833353364412022575210440901367047038809510433676247287644697661689878681622011717096936783416674099491472406632761018247282688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-69426801328967081466949786036364066142323039554569989839892613958009665113228654989491414013438305620655834712536676497202612569411089921078666292500424320209499 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 1269812742057805797723779917454595623374417009838238632785918527157667212125025046758893264953041262284604825582666375846079224605483701702573540174696626918522880) * (121098779874592380306604377503833353364412022575210440901367047038809510433676247287644697661689878681622011717096936783416674099491472406632761018247282688000000000000000000000 : Int) = (329136055627525102259684796014324563530878646820534283776045493577202017298604796603142831469818959906927939773161784672916916431473686544299877880472611459371187523518219725461 : Int) * 1269812742057805797723779917454595623374417009838238632785918527157667212125025046758893264953041262284604825582666375846079224605483701702573540174696626918522880 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G033082F01LogY * q11EdgeS002G033082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G033082F01LogY) * q11EdgeS002G033082F01LogP6) / ((1 : Rat) - (q11EdgeS002G033082F01LogY ^ 2))))) + ((q11EdgeS002G033082F01LogUp - q11EdgeS002G033082F01LogDown) / q11EdgeS002G033082F01LogDown)) + ((q11EdgeS002G033082F01LogK : Rat) * L2.hi)) = N3.frac (329136055627525102259684796014324563530878646820534283776045493577202017298604796603142831469818959906927939773161784672916916431473686544299877880472611459371187523518219725461) (121098779874592380306604377503833353364412022575210440901367047038809510433676247287644697661689878681622011717096936783416674099491472406632761018247282688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (363296339623777140919813132511500060093236067725631322704101141116428531301028741862934092985069636044866035151290810350250022298474417219898283054741848064000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2988377923026 : Int) * 363296339623777140919813132511500060093236067725631322704101141116428531301028741862934092985069636044866035151290810350250022298474417219898283054741848064000000000000000000000 ≤ (987408166882226322241698139984332524852867350743053620554028567150585122396116609074761904927567833671377489910131108309185627135494137987764743436173909395602283227703367565377 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 141479823755751049849500896737167735466005693119274760395544820266465119416032597497108784939778715427331333207022748565390185037769993137692102879027645930312929884507369111552 rfl
  have hInt115 : (987408166882226322241698139984332524852867350743053620554028567150585122396116609074761904927567833671377489910131108309185627135494137987764743436173909395602283227703367565377 : Int) * 1099511627776 < ((2988377923026 : Int)+1) * 363296339623777140919813132511500060093236067725631322704101141116428531301028741862934092985069636044866035151290810350250022298474417219898283054741848064000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 221816515868026091070312235774332324627230374606356562308556320849963411884996144365825308045290920617534701944268061784859837260704424082206180175714202133687070115492630888447 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G033082F01LogY * q11EdgeS002G033082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G033082F01LogY) * q11EdgeS002G033082F01LogP6) / ((1 : Rat) - (q11EdgeS002G033082F01LogY ^ 2))))) + ((q11EdgeS002G033082F01LogK : Rat) * L2.lo))) = N3.frac (2988377923026) 1099511627776 := root129_rdn_cert (2988377923026 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (121098779874592380306604377503833353364412022575210440901367047038809510433676247287644697661689878681622011717096936783416674099491472406632761018247282688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2988377923028 : Int)-1) * 121098779874592380306604377503833353364412022575210440901367047038809510433676247287644697661689878681622011717096936783416674099491472406632761018247282688000000000000000000000 < (329136055627525102259684796014324563530878646820534283776045493577202017298604796603142831469818959906927939773161784672916916431473686544299877880472611459371187523518219725461 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53965346956398830496758603146944324790244018341902684480967711095760261247666269836120061720428148899604213065447845417722383403455512192193502826831626801660052735255942004735 rfl
  have hInt119 : (329136055627525102259684796014324563530878646820534283776045493577202017298604796603142831469818959906927939773161784672916916431473686544299877880472611459371187523518219725461 : Int) * 1099511627776 ≤ (2988377923028 : Int) * 121098779874592380306604377503833353364412022575210440901367047038809510433676247287644697661689878681622011717096936783416674099491472406632761018247282688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 67133432918193549809845774356889028574168004233307756420399335943049249186009977451524635941261729782017798651649091365694290696035960214439258191415655886339947264744057995264 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G033082F01LogY * q11EdgeS002G033082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G033082F01LogY) * q11EdgeS002G033082F01LogP6) / ((1 : Rat) - (q11EdgeS002G033082F01LogY ^ 2))))) + ((q11EdgeS002G033082F01LogUp - q11EdgeS002G033082F01LogDown) / q11EdgeS002G033082F01LogDown)) + ((q11EdgeS002G033082F01LogK : Rat) * L2.hi))) = N3.frac (2988377923028) 1099511627776 := root129_rup_cert (2988377923028 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G033082F01LogPositive.lo = N3.frac (1494188961513) (549755813888) := rfl
  have hBridge122 : q11EdgeS002G033082F01LogPositive.hi = N3.frac (747094480757) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2988377923026 : Int) * 549755813888 = (1494188961513 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G033082F01LogY * q11EdgeS002G033082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G033082F01LogY) * q11EdgeS002G033082F01LogP6) / ((1 : Rat) - (q11EdgeS002G033082F01LogY ^ 2))))) + ((q11EdgeS002G033082F01LogK : Rat) * L2.lo))) = q11EdgeS002G033082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2988377923028 : Int) * 274877906944 = (747094480757 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G033082F01LogY * q11EdgeS002G033082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G033082F01LogY) * q11EdgeS002G033082F01LogP6) / ((1 : Rat) - (q11EdgeS002G033082F01LogY ^ 2))))) + ((q11EdgeS002G033082F01LogUp - q11EdgeS002G033082F01LogDown) / q11EdgeS002G033082F01LogDown)) + ((q11EdgeS002G033082F01LogK : Rat) * L2.hi))) = q11EdgeS002G033082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G033082F01LogValue : QI := ⟨((1494188961513 : Rat) / 549755813888), ((747094480757 : Rat) / 274877906944)⟩
theorem q11EdgeS002G033082F01LogValue_exact : logI q11EdgeS002G033082F01LogArgument = q11EdgeS002G033082F01LogValue := by
  refine q11LogI082_exact q11EdgeS002G033082F01LogArgument q11EdgeS002G033082F01LogK q11EdgeS002G033082F01LogPositive q11EdgeS002G033082F01LogValue q11EdgeS002G033082F01LogK_exact q11EdgeS002G033082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G033082F01LogArgument = N3.frac (5595332813982216028139602603581301) (369360900156925575545416900000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (369360900156925575545416900000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 369360900156925575545416899999999 rfl
  have hInt7 : (0 : Int) * 369360900156925575545416900000000 < (5595332813982216028139602603581301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5595332813982216028139602603581300 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G033082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G033082F01LogPositive.lo = N3.frac (1494188961513) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G033082F01LogPositive.hi = N3.frac (747094480757) (274877906944) := rfl
  have hBridge11 : q11EdgeS002G033082F01LogValue.lo = N3.frac (1494188961513) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G033082F01LogValue.hi = N3.frac (747094480757) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1494188961513 : Int) * 549755813888 = (1494188961513 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G033082F01LogPositive.lo = q11EdgeS002G033082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (747094480757 : Int) * 274877906944 = (747094480757 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS002G033082F01LogPositive.hi = q11EdgeS002G033082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G033082F01AtanMagnitude : Rat := ((74704763161329401 : Rat) / 3811977832031250)
def q11EdgeS002G033082F01AtanReduced : Rat := ((3811977832031250 : Rat) / 74704763161329401)
def q11EdgeS002G033082F01AtanRatio : Rat := ((3811977832031250 : Rat) / 74704763161329401)
def q11EdgeS002G033082F01AtanDown : Rat := ((28052521511 : Rat) / 549755813888)
def q11EdgeS002G033082F01AtanUp : Rat := ((56105043023 : Rat) / 1099511627776)
def q11EdgeS002G033082F01AtanIndex : Nat := 0
theorem q11EdgeS002G033082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G033082F01AtanArgument = q11EdgeS002G033082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS002G033082F01AtanArgument = N3.frac (74704763161329401) (3811977832031250) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3811977832031250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3811977832031249 rfl
  have hInt5 : (0 : Int) * 3811977832031250 ≤ (74704763161329401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 74704763161329401 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G033082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G033082F01AtanMagnitude = N3.frac (74704763161329401) (3811977832031250) := rfl
  have hInt8 : (3811977832031250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3811977832031250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (74704763161329401 : Int) * 3811977832031250 = (74704763161329401 : Int) * 3811977832031250 := rfl
  have hBridge11 : q11EdgeS002G033082F01AtanArgument = q11EdgeS002G033082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G033082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS002G033082F01AtanMagnitude = q11EdgeS002G033082F01AtanReduced := by
  have hBridge1 : q11EdgeS002G033082F01AtanMagnitude = N3.frac (74704763161329401) (3811977832031250) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3811977832031250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3811977832031249 rfl
  have hInt5 : (1 : Int) * 3811977832031250 < (74704763161329401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70892785329298150 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G033082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3811977832031250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (74704763161329401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (74704763161329401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3811977832031250 * (74704763161329401 : Int) = (3811977832031250 : Int) * 1 * (74704763161329401 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G033082F01AtanMagnitude) = N3.frac (3811977832031250) (74704763161329401) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G033082F01AtanReduced = N3.frac (3811977832031250) (74704763161329401) := rfl
  have hInt14 : (74704763161329401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (74704763161329401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3811977832031250 : Int) * 74704763161329401 = (3811977832031250 : Int) * 74704763161329401 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G033082F01AtanMagnitude) = q11EdgeS002G033082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G033082F01AtanIndex_exact : atIdx q11EdgeS002G033082F01AtanReduced = q11EdgeS002G033082F01AtanIndex := by
  have hBridge1 : q11EdgeS002G033082F01AtanReduced = N3.frac (3811977832031250) (74704763161329401) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (74704763161329401 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74704763161329400 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (3811977832031250 : Int) * 8 < (1 : Int) * 74704763161329401 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44208940505079400 rfl
  have hBridge13 : q11EdgeS002G033082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G033082F01AtanIndex]
theorem q11EdgeS002G033082F01AtanRatio_exact : (q11EdgeS002G033082F01AtanReduced - (q11EdgeS002G033082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS002G033082F01AtanReduced * ((q11EdgeS002G033082F01AtanIndex : Rat) / 4)) = q11EdgeS002G033082F01AtanRatio := by
  have hBridge1 : q11EdgeS002G033082F01AtanReduced = N3.frac (3811977832031250) (74704763161329401) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G033082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G033082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G033082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G033082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (74704763161329401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (74704763161329401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3811977832031250 : Int) * 1 - (0 : Int) * 74704763161329401) * (74704763161329401 : Int) = (3811977832031250 : Int) * 74704763161329401 * 1 := rfl
  have hBridge16 : (q11EdgeS002G033082F01AtanReduced - ((q11EdgeS002G033082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (3811977832031250) (74704763161329401) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (74704763161329401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3811977832031250 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 74704763161329401 * 1 := rfl
  have hBridge22 : (q11EdgeS002G033082F01AtanReduced * ((q11EdgeS002G033082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G033082F01AtanReduced * ((q11EdgeS002G033082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (74704763161329401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (74704763161329401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (3811977832031250 : Int) * 1 * (74704763161329401 : Int) = (3811977832031250 : Int) * 74704763161329401 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G033082F01AtanReduced - ((q11EdgeS002G033082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G033082F01AtanReduced * ((q11EdgeS002G033082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (3811977832031250) (74704763161329401) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G033082F01AtanRatio = N3.frac (3811977832031250) (74704763161329401) := rfl
  have hInt35 : (74704763161329401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (74704763161329401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3811977832031250 : Int) * 74704763161329401 = (3811977832031250 : Int) * 74704763161329401 := rfl
  have hBridge38 : ((q11EdgeS002G033082F01AtanReduced - ((q11EdgeS002G033082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G033082F01AtanReduced * ((q11EdgeS002G033082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G033082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G033082F01AtanDown_exact : rdn q11EdgeS002G033082F01AtanRatio = q11EdgeS002G033082F01AtanDown := by
  have hBridge1 : q11EdgeS002G033082F01AtanRatio = N3.frac (3811977832031250) (74704763161329401) := rfl
  have hInt2 : 0 < (74704763161329401 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (56105043022 : Int) * 74704763161329401 ≤ (3811977832031250 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28000430181510178 rfl
  have hInt4 : (3811977832031250 : Int) * 1099511627776 < ((56105043022 : Int)+1) * 74704763161329401 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46704332979819222 rfl
  have hBridge5 : (rdn q11EdgeS002G033082F01AtanRatio) = N3.frac (56105043022) 1099511627776 := root129_rdn_cert (56105043022 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G033082F01AtanDown = N3.frac (28052521511) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (56105043022 : Int) * 549755813888 = (28052521511 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G033082F01AtanRatio) = q11EdgeS002G033082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G033082F01AtanUp_exact : rup q11EdgeS002G033082F01AtanRatio = q11EdgeS002G033082F01AtanUp := by
  have hBridge1 : q11EdgeS002G033082F01AtanRatio = N3.frac (3811977832031250) (74704763161329401) := rfl
  have hInt2 : 0 < (74704763161329401 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((56105043023 : Int)-1) * 74704763161329401 < (3811977832031250 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28000430181510177 rfl
  have hInt4 : (3811977832031250 : Int) * 1099511627776 ≤ (56105043023 : Int) * 74704763161329401 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46704332979819223 rfl
  have hBridge5 : (rup q11EdgeS002G033082F01AtanRatio) = N3.frac (56105043023) 1099511627776 := root129_rup_cert (56105043023 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G033082F01AtanUp = N3.frac (56105043023) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (56105043023 : Int) * 1099511627776 = (56105043023 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G033082F01AtanRatio) = q11EdgeS002G033082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G033082F01AtanH0 : Rat := ((1247173851777663588767191108355807868986763347175027007259890375450841134569375287355305959785191229932662162918148835811 : Rat) / (495 * 2 ^ 390))
def q11EdgeS002G033082F01AtanH1 : Rat := ((1374563596393623278031422760035965106367955461573037082087132787252460977051971365647733524081389 : Rat) / (495 * 2 ^ 312))
def q11EdgeS002G033082F01AtanH2 : Rat := ((2728018706377032112857296190604139863143267786954425535218257731577553731 : Rat) / (495 * 2 ^ 234))
def q11EdgeS002G033082F01AtanH3 : Rat := ((9024766775819903561450090988276211154806854005599 : Rat) / (693 * 2 ^ 156))
def q11EdgeS002G033082F01AtanH4 : Rat := ((3317463508272104170933895 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G033082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G033082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G033082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G033082F01AtanP1 : Rat := ((786943963125117723121 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G033082F01AtanP2 : Rat := ((619280801099066642764407381684983217980641 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G033082F01AtanP3 : Rat := ((487339287904197263264192112990558451961488782531116429376100561 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G033082F01AtanP4 : Rat := ((383508710609901740776860314948988983236623745584765866595313799937556343765850770881 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G033082F01AtanP5 : Rat := ((301799864620359959596122555986920657641049717933858603712574240883733836675586511412331952609093367239601 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G033082F01AtanP6 : Rat := ((237499581534970068990618044846139127435768256251030953099463355023235654207728563170000302092898580164031818947884969984514721 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G033082F01AtanH6_exact : hsum (-q11EdgeS002G033082F01AtanDown ^ 2) 6 0 = q11EdgeS002G033082F01AtanH6 := by
  have hBridge1 : q11EdgeS002G033082F01AtanDown = N3.frac (28052521511) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28052521511 : Int) * (28052521511 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (786943963125117723121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G033082F01AtanDown * q11EdgeS002G033082F01AtanDown) = N3.frac (786943963125117723121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082F01AtanDown ^ 2) = (q11EdgeS002G033082F01AtanDown * q11EdgeS002G033082F01AtanDown) := pow_two q11EdgeS002G033082F01AtanDown
  have hBridge8 : (q11EdgeS002G033082F01AtanDown ^ 2) = N3.frac (786943963125117723121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G033082F01AtanDown ^ 2)) = N3.frac (-786943963125117723121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (786943963125117723121) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G033082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G033082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G033082F01AtanH5_exact : hsum (-q11EdgeS002G033082F01AtanDown ^ 2) 5 1 = q11EdgeS002G033082F01AtanH5 := by
  have hBridge1 : q11EdgeS002G033082F01AtanDown = N3.frac (28052521511) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28052521511 : Int) * (28052521511 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (786943963125117723121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G033082F01AtanDown * q11EdgeS002G033082F01AtanDown) = N3.frac (786943963125117723121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082F01AtanDown ^ 2) = (q11EdgeS002G033082F01AtanDown * q11EdgeS002G033082F01AtanDown) := pow_two q11EdgeS002G033082F01AtanDown
  have hBridge8 : (q11EdgeS002G033082F01AtanDown ^ 2) = N3.frac (786943963125117723121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G033082F01AtanDown ^ 2)) = N3.frac (-786943963125117723121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (786943963125117723121) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G033082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G033082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-786943963125117723121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G033082F01AtanDown ^ 2)) * q11EdgeS002G033082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G033082F01AtanDown ^ 2)) * q11EdgeS002G033082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G033082F01AtanDown ^ 2)) * q11EdgeS002G033082F01AtanH6)) = q11EdgeS002G033082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G033082F01AtanDown ^ 2) 5 0 q11EdgeS002G033082F01AtanH6 q11EdgeS002G033082F01AtanH5 q11EdgeS002G033082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e0f1c6ccafd7e9db : q11EdgeS002G033082F01AtanH4 = N3.frac (3317463508272104170933895) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G033082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082F01AtanH4_exact : hsum (-q11EdgeS002G033082F01AtanDown ^ 2) 4 2 = q11EdgeS002G033082F01AtanH4 := by
  have hBridge1 : q11EdgeS002G033082F01AtanDown = N3.frac (28052521511) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28052521511 : Int) * (28052521511 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (786943963125117723121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G033082F01AtanDown * q11EdgeS002G033082F01AtanDown) = N3.frac (786943963125117723121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082F01AtanDown ^ 2) = (q11EdgeS002G033082F01AtanDown * q11EdgeS002G033082F01AtanDown) := pow_two q11EdgeS002G033082F01AtanDown
  have hBridge8 : (q11EdgeS002G033082F01AtanDown ^ 2) = N3.frac (786943963125117723121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G033082F01AtanDown ^ 2)) = N3.frac (-786943963125117723121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (786943963125117723121) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G033082F01AtanH4 = N3.frac (3317463508272104170933895) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e0f1c6ccafd7e9db
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G033082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-786943963125117723121 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-786943963125117723121 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G033082F01AtanDown ^ 2)) * q11EdgeS002G033082F01AtanH5) = N3.frac (-786943963125117723121) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-786943963125117723121 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3317463508272104170933895 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G033082F01AtanDown ^ 2)) * q11EdgeS002G033082F01AtanH5)) = N3.frac (3317463508272104170933895) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3317463508272104170933895 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3317463508272104170933895 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G033082F01AtanDown ^ 2)) * q11EdgeS002G033082F01AtanH5)) = q11EdgeS002G033082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G033082F01AtanDown ^ 2) 4 1 q11EdgeS002G033082F01AtanH5 q11EdgeS002G033082F01AtanH4 q11EdgeS002G033082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a98302d0a09e79c6 : q11EdgeS002G033082F01AtanH3 = N3.frac (9024766775819903561450090988276211154806854005599) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G033082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082F01AtanH3_exact : hsum (-q11EdgeS002G033082F01AtanDown ^ 2) 3 3 = q11EdgeS002G033082F01AtanH3 := by
  have hBridge1 : q11EdgeS002G033082F01AtanDown = N3.frac (28052521511) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28052521511 : Int) * (28052521511 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (786943963125117723121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G033082F01AtanDown * q11EdgeS002G033082F01AtanDown) = N3.frac (786943963125117723121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082F01AtanDown ^ 2) = (q11EdgeS002G033082F01AtanDown * q11EdgeS002G033082F01AtanDown) := pow_two q11EdgeS002G033082F01AtanDown
  have hBridge8 : (q11EdgeS002G033082F01AtanDown ^ 2) = N3.frac (786943963125117723121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G033082F01AtanDown ^ 2)) = N3.frac (-786943963125117723121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (786943963125117723121) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G033082F01AtanH3 = N3.frac (9024766775819903561450090988276211154806854005599) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a98302d0a09e79c6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G033082F01AtanH4 = N3.frac (3317463508272104170933895) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e0f1c6ccafd7e9db
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-786943963125117723121 : Int) * (3317463508272104170933895 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-2610657880722606419315559165112861330604086295 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G033082F01AtanDown ^ 2)) * q11EdgeS002G033082F01AtanH4) = N3.frac (-2610657880722606419315559165112861330604086295) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-2610657880722606419315559165112861330604086295 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9024766775819903561450090988276211154806854005599 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G033082F01AtanDown ^ 2)) * q11EdgeS002G033082F01AtanH4)) = N3.frac (9024766775819903561450090988276211154806854005599) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9024766775819903561450090988276211154806854005599 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9024766775819903561450090988276211154806854005599 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G033082F01AtanDown ^ 2)) * q11EdgeS002G033082F01AtanH4)) = q11EdgeS002G033082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G033082F01AtanDown ^ 2) 3 2 q11EdgeS002G033082F01AtanH4 q11EdgeS002G033082F01AtanH3 q11EdgeS002G033082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_90b6f627beac60a8 : q11EdgeS002G033082F01AtanH2 = N3.frac (2728018706377032112857296190604139863143267786954425535218257731577553731) (((495 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G033082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082F01AtanH2_exact : hsum (-q11EdgeS002G033082F01AtanDown ^ 2) 2 4 = q11EdgeS002G033082F01AtanH2 := by
  have hBridge1 : q11EdgeS002G033082F01AtanDown = N3.frac (28052521511) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28052521511 : Int) * (28052521511 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (786943963125117723121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G033082F01AtanDown * q11EdgeS002G033082F01AtanDown) = N3.frac (786943963125117723121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082F01AtanDown ^ 2) = (q11EdgeS002G033082F01AtanDown * q11EdgeS002G033082F01AtanDown) := pow_two q11EdgeS002G033082F01AtanDown
  have hBridge8 : (q11EdgeS002G033082F01AtanDown ^ 2) = N3.frac (786943963125117723121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G033082F01AtanDown ^ 2)) = N3.frac (-786943963125117723121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (786943963125117723121) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G033082F01AtanH2 = N3.frac (2728018706377032112857296190604139863143267786954425535218257731577553731) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_90b6f627beac60a8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G033082F01AtanH3 = N3.frac (9024766775819903561450090988276211154806854005599) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a98302d0a09e79c6
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-786943963125117723121 : Int) * (9024766775819903561450090988276211154806854005599 : Int) * (((99 * 2 ^ 234 : Nat) : Int) : Int) = (-1014569390406229393373426171512443205474273205009508125220372209393497 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G033082F01AtanDown ^ 2)) * q11EdgeS002G033082F01AtanH3) = N3.frac (-1014569390406229393373426171512443205474273205009508125220372209393497) (((99 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 234 : Nat) : Int) + (-1014569390406229393373426171512443205474273205009508125220372209393497 : Int) * 5) * (((495 * 2 ^ 234 : Nat) : Int) : Int) = (2728018706377032112857296190604139863143267786954425535218257731577553731 : Int) * 5 * ((99 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G033082F01AtanDown ^ 2)) * q11EdgeS002G033082F01AtanH3)) = N3.frac (2728018706377032112857296190604139863143267786954425535218257731577553731) (((495 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (2728018706377032112857296190604139863143267786954425535218257731577553731 : Int) * ((495 * 2 ^ 234 : Nat) : Int) = (2728018706377032112857296190604139863143267786954425535218257731577553731 : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G033082F01AtanDown ^ 2)) * q11EdgeS002G033082F01AtanH3)) = q11EdgeS002G033082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G033082F01AtanDown ^ 2) 2 3 q11EdgeS002G033082F01AtanH3 q11EdgeS002G033082F01AtanH2 q11EdgeS002G033082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_69ef1820281c93d4 : q11EdgeS002G033082F01AtanH1 = N3.frac (1374563596393623278031422760035965106367955461573037082087132787252460977051971365647733524081389) (((495 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G033082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082F01AtanH1_exact : hsum (-q11EdgeS002G033082F01AtanDown ^ 2) 1 5 = q11EdgeS002G033082F01AtanH1 := by
  have hBridge1 : q11EdgeS002G033082F01AtanDown = N3.frac (28052521511) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28052521511 : Int) * (28052521511 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (786943963125117723121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G033082F01AtanDown * q11EdgeS002G033082F01AtanDown) = N3.frac (786943963125117723121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082F01AtanDown ^ 2) = (q11EdgeS002G033082F01AtanDown * q11EdgeS002G033082F01AtanDown) := pow_two q11EdgeS002G033082F01AtanDown
  have hBridge8 : (q11EdgeS002G033082F01AtanDown ^ 2) = N3.frac (786943963125117723121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G033082F01AtanDown ^ 2)) = N3.frac (-786943963125117723121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (786943963125117723121) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G033082F01AtanH1 = N3.frac (1374563596393623278031422760035965106367955461573037082087132787252460977051971365647733524081389) (((495 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_69ef1820281c93d4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G033082F01AtanH2 = N3.frac (2728018706377032112857296190604139863143267786954425535218257731577553731) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_90b6f627beac60a8
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-786943963125117723121 : Int) * (2728018706377032112857296190604139863143267786954425535218257731577553731 : Int) * (((495 * 2 ^ 312 : Nat) : Int) : Int) = (-2146797852275798512243574018629029997068937602149273542796374039204080580082113859253758514451 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G033082F01AtanDown ^ 2)) * q11EdgeS002G033082F01AtanH2) = N3.frac (-2146797852275798512243574018629029997068937602149273542796374039204080580082113859253758514451) (((495 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 312 : Nat) : Int) + (-2146797852275798512243574018629029997068937602149273542796374039204080580082113859253758514451 : Int) * 3) * (((495 * 2 ^ 312 : Nat) : Int) : Int) = (1374563596393623278031422760035965106367955461573037082087132787252460977051971365647733524081389 : Int) * 3 * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G033082F01AtanDown ^ 2)) * q11EdgeS002G033082F01AtanH2)) = N3.frac (1374563596393623278031422760035965106367955461573037082087132787252460977051971365647733524081389) (((495 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1374563596393623278031422760035965106367955461573037082087132787252460977051971365647733524081389 : Int) * ((495 * 2 ^ 312 : Nat) : Int) = (1374563596393623278031422760035965106367955461573037082087132787252460977051971365647733524081389 : Int) * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G033082F01AtanDown ^ 2)) * q11EdgeS002G033082F01AtanH2)) = q11EdgeS002G033082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G033082F01AtanDown ^ 2) 1 4 q11EdgeS002G033082F01AtanH2 q11EdgeS002G033082F01AtanH1 q11EdgeS002G033082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_6d29542d5084fb3b : q11EdgeS002G033082F01AtanH0 = N3.frac (1247173851777663588767191108355807868986763347175027007259890375450841134569375287355305959785191229932662162918148835811) (((495 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G033082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082F01AtanH0_exact : hsum (-q11EdgeS002G033082F01AtanDown ^ 2) 0 6 = q11EdgeS002G033082F01AtanH0 := by
  have hBridge1 : q11EdgeS002G033082F01AtanDown = N3.frac (28052521511) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28052521511 : Int) * (28052521511 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (786943963125117723121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G033082F01AtanDown * q11EdgeS002G033082F01AtanDown) = N3.frac (786943963125117723121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082F01AtanDown ^ 2) = (q11EdgeS002G033082F01AtanDown * q11EdgeS002G033082F01AtanDown) := pow_two q11EdgeS002G033082F01AtanDown
  have hBridge8 : (q11EdgeS002G033082F01AtanDown ^ 2) = N3.frac (786943963125117723121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G033082F01AtanDown ^ 2)) = N3.frac (-786943963125117723121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (786943963125117723121) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G033082F01AtanH0 = N3.frac (1247173851777663588767191108355807868986763347175027007259890375450841134569375287355305959785191229932662162918148835811) (((495 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_6d29542d5084fb3b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G033082F01AtanH1 = N3.frac (1374563596393623278031422760035965106367955461573037082087132787252460977051971365647733524081389) (((495 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_69ef1820281c93d4
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-786943963125117723121 : Int) * (1374563596393623278031422760035965106367955461573037082087132787252460977051971365647733524081389 : Int) * (((495 * 2 ^ 390 : Nat) : Int) : Int) = (-1081704524113512677808882016741816358162792913318343180711559595663331151656344814297995169562897568091811814771095069 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G033082F01AtanDown ^ 2)) * q11EdgeS002G033082F01AtanH1) = N3.frac (-1081704524113512677808882016741816358162792913318343180711559595663331151656344814297995169562897568091811814771095069) (((495 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 390 : Nat) : Int) + (-1081704524113512677808882016741816358162792913318343180711559595663331151656344814297995169562897568091811814771095069 : Int) * 1) * (((495 * 2 ^ 390 : Nat) : Int) : Int) = (1247173851777663588767191108355807868986763347175027007259890375450841134569375287355305959785191229932662162918148835811 : Int) * 1 * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G033082F01AtanDown ^ 2)) * q11EdgeS002G033082F01AtanH1)) = N3.frac (1247173851777663588767191108355807868986763347175027007259890375450841134569375287355305959785191229932662162918148835811) (((495 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1247173851777663588767191108355807868986763347175027007259890375450841134569375287355305959785191229932662162918148835811 : Int) * ((495 * 2 ^ 390 : Nat) : Int) = (1247173851777663588767191108355807868986763347175027007259890375450841134569375287355305959785191229932662162918148835811 : Int) * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G033082F01AtanDown ^ 2)) * q11EdgeS002G033082F01AtanH1)) = q11EdgeS002G033082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G033082F01AtanDown ^ 2) 0 5 q11EdgeS002G033082F01AtanH1 q11EdgeS002G033082F01AtanH0 q11EdgeS002G033082F01AtanH1_exact hBridge33
theorem q11EdgeS002G033082F01AtanP0_exact : (q11EdgeS002G033082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G033082F01AtanP0 := by
  have hBridge1 : q11EdgeS002G033082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G033082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_7520f4d466172e99 : q11EdgeS002G033082F01AtanP1 = N3.frac (786943963125117723121) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G033082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082F01AtanP1_exact : (q11EdgeS002G033082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G033082F01AtanP1 := by
  have hBridge1 : q11EdgeS002G033082F01AtanP1 = N3.frac (786943963125117723121) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_7520f4d466172e99
  have hBridge2 : q11EdgeS002G033082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G033082F01AtanDown = N3.frac (28052521511) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28052521511 : Int) * (28052521511 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (786943963125117723121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G033082F01AtanDown * q11EdgeS002G033082F01AtanDown) = N3.frac (786943963125117723121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082F01AtanDown ^ 2) = (q11EdgeS002G033082F01AtanDown * q11EdgeS002G033082F01AtanDown) := pow_two q11EdgeS002G033082F01AtanDown
  have hBridge10 : (q11EdgeS002G033082F01AtanDown ^ 2) = N3.frac (786943963125117723121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (786943963125117723121 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (786943963125117723121 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G033082F01AtanP0 * (q11EdgeS002G033082F01AtanDown ^ 2)) = N3.frac (786943963125117723121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (786943963125117723121 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (786943963125117723121 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G033082F01AtanP0 * (q11EdgeS002G033082F01AtanDown ^ 2)) = q11EdgeS002G033082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082F01AtanDown ^ 2) 0 q11EdgeS002G033082F01AtanP0 q11EdgeS002G033082F01AtanP1 q11EdgeS002G033082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_0777c5e62cdaed71 : q11EdgeS002G033082F01AtanP2 = N3.frac (619280801099066642764407381684983217980641) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G033082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082F01AtanP2_exact : (q11EdgeS002G033082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G033082F01AtanP2 := by
  have hBridge1 : q11EdgeS002G033082F01AtanP2 = N3.frac (619280801099066642764407381684983217980641) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_0777c5e62cdaed71
  have hBridge2 : q11EdgeS002G033082F01AtanP1 = N3.frac (786943963125117723121) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_7520f4d466172e99
  have hBridge3 : q11EdgeS002G033082F01AtanDown = N3.frac (28052521511) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28052521511 : Int) * (28052521511 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (786943963125117723121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G033082F01AtanDown * q11EdgeS002G033082F01AtanDown) = N3.frac (786943963125117723121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082F01AtanDown ^ 2) = (q11EdgeS002G033082F01AtanDown * q11EdgeS002G033082F01AtanDown) := pow_two q11EdgeS002G033082F01AtanDown
  have hBridge10 : (q11EdgeS002G033082F01AtanDown ^ 2) = N3.frac (786943963125117723121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (786943963125117723121 : Int) * (786943963125117723121 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (619280801099066642764407381684983217980641 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G033082F01AtanP1 * (q11EdgeS002G033082F01AtanDown ^ 2)) = N3.frac (619280801099066642764407381684983217980641) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (619280801099066642764407381684983217980641 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (619280801099066642764407381684983217980641 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G033082F01AtanP1 * (q11EdgeS002G033082F01AtanDown ^ 2)) = q11EdgeS002G033082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082F01AtanDown ^ 2) 1 q11EdgeS002G033082F01AtanP1 q11EdgeS002G033082F01AtanP2 q11EdgeS002G033082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a792cac5650d2f9d : q11EdgeS002G033082F01AtanP3 = N3.frac (487339287904197263264192112990558451961488782531116429376100561) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G033082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082F01AtanP3_exact : (q11EdgeS002G033082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G033082F01AtanP3 := by
  have hBridge1 : q11EdgeS002G033082F01AtanP3 = N3.frac (487339287904197263264192112990558451961488782531116429376100561) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a792cac5650d2f9d
  have hBridge2 : q11EdgeS002G033082F01AtanP2 = N3.frac (619280801099066642764407381684983217980641) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_0777c5e62cdaed71
  have hBridge3 : q11EdgeS002G033082F01AtanDown = N3.frac (28052521511) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28052521511 : Int) * (28052521511 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (786943963125117723121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G033082F01AtanDown * q11EdgeS002G033082F01AtanDown) = N3.frac (786943963125117723121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082F01AtanDown ^ 2) = (q11EdgeS002G033082F01AtanDown * q11EdgeS002G033082F01AtanDown) := pow_two q11EdgeS002G033082F01AtanDown
  have hBridge10 : (q11EdgeS002G033082F01AtanDown ^ 2) = N3.frac (786943963125117723121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (619280801099066642764407381684983217980641 : Int) * (786943963125117723121 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (487339287904197263264192112990558451961488782531116429376100561 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G033082F01AtanP2 * (q11EdgeS002G033082F01AtanDown ^ 2)) = N3.frac (487339287904197263264192112990558451961488782531116429376100561) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (487339287904197263264192112990558451961488782531116429376100561 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (487339287904197263264192112990558451961488782531116429376100561 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G033082F01AtanP2 * (q11EdgeS002G033082F01AtanDown ^ 2)) = q11EdgeS002G033082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082F01AtanDown ^ 2) 2 q11EdgeS002G033082F01AtanP2 q11EdgeS002G033082F01AtanP3 q11EdgeS002G033082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_1b916ab69a828924 : q11EdgeS002G033082F01AtanP4 = N3.frac (383508710609901740776860314948988983236623745584765866595313799937556343765850770881) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G033082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082F01AtanP4_exact : (q11EdgeS002G033082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G033082F01AtanP4 := by
  have hBridge1 : q11EdgeS002G033082F01AtanP4 = N3.frac (383508710609901740776860314948988983236623745584765866595313799937556343765850770881) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_1b916ab69a828924
  have hBridge2 : q11EdgeS002G033082F01AtanP3 = N3.frac (487339287904197263264192112990558451961488782531116429376100561) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a792cac5650d2f9d
  have hBridge3 : q11EdgeS002G033082F01AtanDown = N3.frac (28052521511) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28052521511 : Int) * (28052521511 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (786943963125117723121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G033082F01AtanDown * q11EdgeS002G033082F01AtanDown) = N3.frac (786943963125117723121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082F01AtanDown ^ 2) = (q11EdgeS002G033082F01AtanDown * q11EdgeS002G033082F01AtanDown) := pow_two q11EdgeS002G033082F01AtanDown
  have hBridge10 : (q11EdgeS002G033082F01AtanDown ^ 2) = N3.frac (786943963125117723121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (487339287904197263264192112990558451961488782531116429376100561 : Int) * (786943963125117723121 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (383508710609901740776860314948988983236623745584765866595313799937556343765850770881 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G033082F01AtanP3 * (q11EdgeS002G033082F01AtanDown ^ 2)) = N3.frac (383508710609901740776860314948988983236623745584765866595313799937556343765850770881) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (383508710609901740776860314948988983236623745584765866595313799937556343765850770881 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (383508710609901740776860314948988983236623745584765866595313799937556343765850770881 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G033082F01AtanP3 * (q11EdgeS002G033082F01AtanDown ^ 2)) = q11EdgeS002G033082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082F01AtanDown ^ 2) 3 q11EdgeS002G033082F01AtanP3 q11EdgeS002G033082F01AtanP4 q11EdgeS002G033082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_3acb2824ff08172d : q11EdgeS002G033082F01AtanP5 = N3.frac (301799864620359959596122555986920657641049717933858603712574240883733836675586511412331952609093367239601) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G033082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082F01AtanP5_exact : (q11EdgeS002G033082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G033082F01AtanP5 := by
  have hBridge1 : q11EdgeS002G033082F01AtanP5 = N3.frac (301799864620359959596122555986920657641049717933858603712574240883733836675586511412331952609093367239601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_3acb2824ff08172d
  have hBridge2 : q11EdgeS002G033082F01AtanP4 = N3.frac (383508710609901740776860314948988983236623745584765866595313799937556343765850770881) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_1b916ab69a828924
  have hBridge3 : q11EdgeS002G033082F01AtanDown = N3.frac (28052521511) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28052521511 : Int) * (28052521511 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (786943963125117723121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G033082F01AtanDown * q11EdgeS002G033082F01AtanDown) = N3.frac (786943963125117723121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082F01AtanDown ^ 2) = (q11EdgeS002G033082F01AtanDown * q11EdgeS002G033082F01AtanDown) := pow_two q11EdgeS002G033082F01AtanDown
  have hBridge10 : (q11EdgeS002G033082F01AtanDown ^ 2) = N3.frac (786943963125117723121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (383508710609901740776860314948988983236623745584765866595313799937556343765850770881 : Int) * (786943963125117723121 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (301799864620359959596122555986920657641049717933858603712574240883733836675586511412331952609093367239601 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G033082F01AtanP4 * (q11EdgeS002G033082F01AtanDown ^ 2)) = N3.frac (301799864620359959596122555986920657641049717933858603712574240883733836675586511412331952609093367239601) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (301799864620359959596122555986920657641049717933858603712574240883733836675586511412331952609093367239601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (301799864620359959596122555986920657641049717933858603712574240883733836675586511412331952609093367239601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G033082F01AtanP4 * (q11EdgeS002G033082F01AtanDown ^ 2)) = q11EdgeS002G033082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082F01AtanDown ^ 2) 4 q11EdgeS002G033082F01AtanP4 q11EdgeS002G033082F01AtanP5 q11EdgeS002G033082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_6ecf8ea4e301f46e : q11EdgeS002G033082F01AtanP6 = N3.frac (237499581534970068990618044846139127435768256251030953099463355023235654207728563170000302092898580164031818947884969984514721) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G033082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082F01AtanP6_exact : (q11EdgeS002G033082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G033082F01AtanP6 := by
  have hBridge1 : q11EdgeS002G033082F01AtanP6 = N3.frac (237499581534970068990618044846139127435768256251030953099463355023235654207728563170000302092898580164031818947884969984514721) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_6ecf8ea4e301f46e
  have hBridge2 : q11EdgeS002G033082F01AtanP5 = N3.frac (301799864620359959596122555986920657641049717933858603712574240883733836675586511412331952609093367239601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_3acb2824ff08172d
  have hBridge3 : q11EdgeS002G033082F01AtanDown = N3.frac (28052521511) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28052521511 : Int) * (28052521511 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (786943963125117723121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G033082F01AtanDown * q11EdgeS002G033082F01AtanDown) = N3.frac (786943963125117723121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082F01AtanDown ^ 2) = (q11EdgeS002G033082F01AtanDown * q11EdgeS002G033082F01AtanDown) := pow_two q11EdgeS002G033082F01AtanDown
  have hBridge10 : (q11EdgeS002G033082F01AtanDown ^ 2) = N3.frac (786943963125117723121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (301799864620359959596122555986920657641049717933858603712574240883733836675586511412331952609093367239601 : Int) * (786943963125117723121 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (237499581534970068990618044846139127435768256251030953099463355023235654207728563170000302092898580164031818947884969984514721 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G033082F01AtanP5 * (q11EdgeS002G033082F01AtanDown ^ 2)) = N3.frac (237499581534970068990618044846139127435768256251030953099463355023235654207728563170000302092898580164031818947884969984514721) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (237499581534970068990618044846139127435768256251030953099463355023235654207728563170000302092898580164031818947884969984514721 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (237499581534970068990618044846139127435768256251030953099463355023235654207728563170000302092898580164031818947884969984514721 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G033082F01AtanP5 * (q11EdgeS002G033082F01AtanDown ^ 2)) = q11EdgeS002G033082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082F01AtanDown ^ 2) 5 q11EdgeS002G033082F01AtanP5 q11EdgeS002G033082F01AtanP6 q11EdgeS002G033082F01AtanP5_exact hBridge19
def q11EdgeS002G033082F01AtanSeries : QI := ⟨((137461764716828427961147388754784576678331067200182313757516091231961260001517804934369900563715095664250000015892573383911040290909753553753077136846686967 : Rat) / (6435 * 2 ^ 507)), ((137461764719280638160657178680255377359389720519563910237485707585037554015931917722803479895017503246944500831050696399914020356673700239121836590145795337 : Rat) / (6435 * 2 ^ 507))⟩
def q11EdgeS002G033082F01AtanShifted : QI := ⟨((137461764716828427961147388754784576678331067200182313757516091231961260001517804934369900563715095664250000015892573383911040290909753553753077136846686967 : Rat) / (6435 * 2 ^ 507)), ((137461764719280638160657178680255377359389720519563910237485707585037554015931917722803479895017503246944500831050696399914020356673700239121836590145795337 : Rat) / (6435 * 2 ^ 507))⟩
def q11EdgeS002G033082F01AtanPositive : QI := ⟨((78158583121693397530803134353926310902606271902345708090738463878756079208496351763260408820535750490391144974463046172130299304667176329605211454123378647789711808496603 : Rat) / (122737884521484375 * 2 ^ 507)), ((78158583121740169728774305195239296730214780465707760642550800513496909668919289155663071035929110995867634239206720005916561660198389900806786157390622658195268071619621 : Rat) / (122737884521484375 * 2 ^ 507))⟩
def q11EdgeS002G033082F01AtanValue : QI := ⟨((1671052402269 : Rat) / 1099511627776), ((1671052402271 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_49bd72315714fcca : q11EdgeS002G033082F01AtanSeries.lo = N3.frac (137461764716828427961147388754784576678331067200182313757516091231961260001517804934369900563715095664250000015892573383911040290909753553753077136846686967) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G033082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3637b1e0a816eb63 : q11EdgeS002G033082F01AtanSeries.hi = N3.frac (137461764719280638160657178680255377359389720519563910237485707585037554015931917722803479895017503246944500831050696399914020356673700239121836590145795337) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G033082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082F01AtanSeries_exact : atser q11EdgeS002G033082F01AtanRatio = q11EdgeS002G033082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G033082F01AtanRatio q11EdgeS002G033082F01AtanDown q11EdgeS002G033082F01AtanUp q11EdgeS002G033082F01AtanH0 q11EdgeS002G033082F01AtanP6 q11EdgeS002G033082F01AtanSeries
    q11EdgeS002G033082F01AtanDown_exact q11EdgeS002G033082F01AtanUp_exact q11EdgeS002G033082F01AtanH0_exact q11EdgeS002G033082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G033082F01AtanDown = N3.frac (28052521511) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G033082F01AtanUp = N3.frac (56105043023) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G033082F01AtanH0 = N3.frac (1247173851777663588767191108355807868986763347175027007259890375450841134569375287355305959785191229932662162918148835811) (((495 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_6d29542d5084fb3b
  have hBridge7 : q11EdgeS002G033082F01AtanP6 = N3.frac (237499581534970068990618044846139127435768256251030953099463355023235654207728563170000302092898580164031818947884969984514721) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_6ecf8ea4e301f46e
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (28052521511 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28052521511 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G033082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (28052521511 : Int) * (1247173851777663588767191108355807868986763347175027007259890375450841134569375287355305959785191229932662162918148835811 : Int) * (((495 * 2 ^ 429 : Nat) : Int) : Int) = (34986371304949633413213086538199232086534248570893806203164027924836587250551045970366526736860577916934552406757156748887684630421 : Int) * 549755813888 * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G033082F01AtanDown * q11EdgeS002G033082F01AtanH0) = N3.frac (34986371304949633413213086538199232086534248570893806203164027924836587250551045970366526736860577916934552406757156748887684630421) (((495 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (28052521511 : Int) * (237499581534970068990618044846139127435768256251030953099463355023235654207728563170000302092898580164031818947884969984514721 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (6662462119863246259100466760231080557690659279293006027749527889345548094484463180775555824337535740392860509524000508444188547748663431 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G033082F01AtanDown * q11EdgeS002G033082F01AtanP6) = N3.frac (6662462119863246259100466760231080557690659279293006027749527889345548094484463180775555824337535740392860509524000508444188547748663431) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (6662462119863246259100466760231080557690659279293006027749527889345548094484463180775555824337535740392860509524000508444188547748663431 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (6662462119863246259100466760231080557690659279293006027749527889345548094484463180775555824337535740392860509524000508444188547748663431 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G033082F01AtanDown * q11EdgeS002G033082F01AtanP6) / (13 : Rat)) = N3.frac (6662462119863246259100466760231080557690659279293006027749527889345548094484463180775555824337535740392860509524000508444188547748663431) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((34986371304949633413213086538199232086534248570893806203164027924836587250551045970366526736860577916934552406757156748887684630421 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (6662462119863246259100466760231080557690659279293006027749527889345548094484463180775555824337535740392860509524000508444188547748663431 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (137461764716828427961147388754784576678331067200182313757516091231961260001517804934369900563715095664250000015892573383911040290909753553753077136846686967 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G033082F01AtanDown * q11EdgeS002G033082F01AtanH0) - ((q11EdgeS002G033082F01AtanDown * q11EdgeS002G033082F01AtanP6) / (13 : Rat))) = N3.frac (137461764716828427961147388754784576678331067200182313757516091231961260001517804934369900563715095664250000015892573383911040290909753553753077136846686967) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((34986371304949633413213086538199232086534248570893806203164027924836587250551045970366526736860577916934552406757156748887684630421 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (6662462119863246259100466760231080557690659279293006027749527889345548094484463180775555824337535740392860509524000508444188547748663431 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (137461764716828434556984887419398373187793159828952065871268777732037227473550415386462514103333644632050266110052956372842944719670256913499739408023483657 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G033082F01AtanDown * q11EdgeS002G033082F01AtanH0) + ((q11EdgeS002G033082F01AtanDown * q11EdgeS002G033082F01AtanP6) / (13 : Rat))) = N3.frac (137461764716828434556984887419398373187793159828952065871268777732037227473550415386462514103333644632050266110052956372842944719670256913499739408023483657) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((56105043023 : Int) * 549755813888 - (28052521511 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS002G033082F01AtanUp - q11EdgeS002G033082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((137461764716828434556984887419398373187793159828952065871268777732037227473550415386462514103333644632050266110052956372842944719670256913499739408023483657 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 507 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (137461764719280638160657178680255377359389720519563910237485707585037554015931917722803479895017503246944500831050696399914020356673700239121836590145795337 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G033082F01AtanDown * q11EdgeS002G033082F01AtanH0) + ((q11EdgeS002G033082F01AtanDown * q11EdgeS002G033082F01AtanP6) / (13 : Rat))) + (q11EdgeS002G033082F01AtanUp - q11EdgeS002G033082F01AtanDown)) = N3.frac (137461764719280638160657178680255377359389720519563910237485707585037554015931917722803479895017503246944500831050696399914020356673700239121836590145795337) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G033082F01AtanSeries.lo = N3.frac (137461764716828427961147388754784576678331067200182313757516091231961260001517804934369900563715095664250000015892573383911040290909753553753077136846686967) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_49bd72315714fcca
  have hBridge52 : q11EdgeS002G033082F01AtanSeries.hi = N3.frac (137461764719280638160657178680255377359389720519563910237485707585037554015931917722803479895017503246944500831050696399914020356673700239121836590145795337) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3637b1e0a816eb63
  have hInt53 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (137461764716828427961147388754784576678331067200182313757516091231961260001517804934369900563715095664250000015892573383911040290909753553753077136846686967 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (137461764716828427961147388754784576678331067200182313757516091231961260001517804934369900563715095664250000015892573383911040290909753553753077136846686967 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G033082F01AtanDown * q11EdgeS002G033082F01AtanH0) - ((q11EdgeS002G033082F01AtanDown * q11EdgeS002G033082F01AtanP6) / (13 : Rat))) = q11EdgeS002G033082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (137461764719280638160657178680255377359389720519563910237485707585037554015931917722803479895017503246944500831050696399914020356673700239121836590145795337 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (137461764719280638160657178680255377359389720519563910237485707585037554015931917722803479895017503246944500831050696399914020356673700239121836590145795337 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G033082F01AtanDown * q11EdgeS002G033082F01AtanH0) + ((q11EdgeS002G033082F01AtanDown * q11EdgeS002G033082F01AtanP6) / (13 : Rat))) + (q11EdgeS002G033082F01AtanUp - q11EdgeS002G033082F01AtanDown)) = q11EdgeS002G033082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_0019327e8ca7fc70 : q11EdgeS002G033082F01AtanShifted.lo = N3.frac (137461764716828427961147388754784576678331067200182313757516091231961260001517804934369900563715095664250000015892573383911040290909753553753077136846686967) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G033082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fe861151e7b6c137 : q11EdgeS002G033082F01AtanShifted.hi = N3.frac (137461764719280638160657178680255377359389720519563910237485707585037554015931917722803479895017503246944500831050696399914020356673700239121836590145795337) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G033082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082F01AtanShifted_exact : atanS q11EdgeS002G033082F01AtanReduced = q11EdgeS002G033082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G033082F01AtanReduced q11EdgeS002G033082F01AtanRatio q11EdgeS002G033082F01AtanIndex q11EdgeS002G033082F01AtanSeries q11EdgeS002G033082F01AtanShifted
    q11EdgeS002G033082F01AtanIndex_exact q11EdgeS002G033082F01AtanRatio_exact q11EdgeS002G033082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G033082F01AtanSeries.lo = N3.frac (137461764716828427961147388754784576678331067200182313757516091231961260001517804934369900563715095664250000015892573383911040290909753553753077136846686967) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_49bd72315714fcca
  have hBridge5 : q11EdgeS002G033082F01AtanSeries.hi = N3.frac (137461764719280638160657178680255377359389720519563910237485707585037554015931917722803479895017503246944500831050696399914020356673700239121836590145795337) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3637b1e0a816eb63
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) + (137461764716828427961147388754784576678331067200182313757516091231961260001517804934369900563715095664250000015892573383911040290909753553753077136846686967 : Int) * 1) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (137461764716828427961147388754784576678331067200182313757516091231961260001517804934369900563715095664250000015892573383911040290909753553753077136846686967 : Int) * 1 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G033082F01AtanSeries.lo) = N3.frac (137461764716828427961147388754784576678331067200182313757516091231961260001517804934369900563715095664250000015892573383911040290909753553753077136846686967) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) + (137461764719280638160657178680255377359389720519563910237485707585037554015931917722803479895017503246944500831050696399914020356673700239121836590145795337 : Int) * 1) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (137461764719280638160657178680255377359389720519563910237485707585037554015931917722803479895017503246944500831050696399914020356673700239121836590145795337 : Int) * 1 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G033082F01AtanSeries.hi) = N3.frac (137461764719280638160657178680255377359389720519563910237485707585037554015931917722803479895017503246944500831050696399914020356673700239121836590145795337) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G033082F01AtanShifted.lo = N3.frac (137461764716828427961147388754784576678331067200182313757516091231961260001517804934369900563715095664250000015892573383911040290909753553753077136846686967) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0019327e8ca7fc70
  have hBridge17 : q11EdgeS002G033082F01AtanShifted.hi = N3.frac (137461764719280638160657178680255377359389720519563910237485707585037554015931917722803479895017503246944500831050696399914020356673700239121836590145795337) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fe861151e7b6c137
  have hInt18 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (137461764716828427961147388754784576678331067200182313757516091231961260001517804934369900563715095664250000015892573383911040290909753553753077136846686967 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (137461764716828427961147388754784576678331067200182313757516091231961260001517804934369900563715095664250000015892573383911040290909753553753077136846686967 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G033082F01AtanSeries.lo) = q11EdgeS002G033082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (137461764719280638160657178680255377359389720519563910237485707585037554015931917722803479895017503246944500831050696399914020356673700239121836590145795337 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (137461764719280638160657178680255377359389720519563910237485707585037554015931917722803479895017503246944500831050696399914020356673700239121836590145795337 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G033082F01AtanSeries.hi) = q11EdgeS002G033082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G033082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_ed70703d6235bc77 : q11EdgeS002G033082F01AtanPositive.lo = N3.frac (78158583121693397530803134353926310902606271902345708090738463878756079208496351763260408820535750490391144974463046172130299304667176329605211454123378647789711808496603) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G033082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_94e7b1e4ad4df26f : q11EdgeS002G033082F01AtanPositive.hi = N3.frac (78158583121740169728774305195239296730214780465707760642550800513496909668919289155663071035929110995867634239206720005916561660198389900806786157390622658195268071619621) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G033082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082F01AtanPositive_exact : atanP q11EdgeS002G033082F01AtanMagnitude = q11EdgeS002G033082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G033082F01AtanMagnitude q11EdgeS002G033082F01AtanReduced q11EdgeS002G033082F01AtanShifted q11EdgeS002G033082F01AtanPositive
    q11EdgeS002G033082F01AtanReduced_exact q11EdgeS002G033082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G033082F01AtanMagnitude = N3.frac (74704763161329401) (3811977832031250) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3811977832031250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3811977832031249 rfl
  have hInt7 : (1 : Int) * 3811977832031250 < (74704763161329401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70892785329298150 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G033082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G033082F01AtanShifted.lo = N3.frac (137461764716828427961147388754784576678331067200182313757516091231961260001517804934369900563715095664250000015892573383911040290909753553753077136846686967) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0019327e8ca7fc70
  have hBridge24 : q11EdgeS002G033082F01AtanShifted.hi = N3.frac (137461764719280638160657178680255377359389720519563910237485707585037554015931917722803479895017503246944500831050696399914020356673700239121836590145795337) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fe861151e7b6c137
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) - (137461764719280638160657178680255377359389720519563910237485707585037554015931917722803479895017503246944500831050696399914020356673700239121836590145795337 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) = (78158583121693397530803134353926310902606271902345708090738463878756079208496351763260408820535750490391144974463046172130299304667176329605211454123378647789711808496603 : Int) * 100000000000000000000 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G033082F01AtanShifted.hi) = N3.frac (78158583121693397530803134353926310902606271902345708090738463878756079208496351763260408820535750490391144974463046172130299304667176329605211454123378647789711808496603) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) - (137461764716828427961147388754784576678331067200182313757516091231961260001517804934369900563715095664250000015892573383911040290909753553753077136846686967 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) = (78158583121740169728774305195239296730214780465707760642550800513496909668919289155663071035929110995867634239206720005916561660198389900806786157390622658195268071619621 : Int) * 200000000000000000000 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G033082F01AtanShifted.lo) = N3.frac (78158583121740169728774305195239296730214780465707760642550800513496909668919289155663071035929110995867634239206720005916561660198389900806786157390622658195268071619621) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G033082F01AtanPositive.lo = N3.frac (78158583121693397530803134353926310902606271902345708090738463878756079208496351763260408820535750490391144974463046172130299304667176329605211454123378647789711808496603) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ed70703d6235bc77
  have hBridge46 : q11EdgeS002G033082F01AtanPositive.hi = N3.frac (78158583121740169728774305195239296730214780465707760642550800513496909668919289155663071035929110995867634239206720005916561660198389900806786157390622658195268071619621) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_94e7b1e4ad4df26f
  have hInt47 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (78158583121693397530803134353926310902606271902345708090738463878756079208496351763260408820535750490391144974463046172130299304667176329605211454123378647789711808496603 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) = (78158583121693397530803134353926310902606271902345708090738463878756079208496351763260408820535750490391144974463046172130299304667176329605211454123378647789711808496603 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G033082F01AtanShifted.hi) = q11EdgeS002G033082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (78158583121740169728774305195239296730214780465707760642550800513496909668919289155663071035929110995867634239206720005916561660198389900806786157390622658195268071619621 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) = (78158583121740169728774305195239296730214780465707760642550800513496909668919289155663071035929110995867634239206720005916561660198389900806786157390622658195268071619621 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G033082F01AtanShifted.lo) = q11EdgeS002G033082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G033082F01AtanValue_exact : atanI q11EdgeS002G033082F01AtanArgument = q11EdgeS002G033082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G033082F01AtanArgument q11EdgeS002G033082F01AtanMagnitude q11EdgeS002G033082F01AtanPositive q11EdgeS002G033082F01AtanValue
    q11EdgeS002G033082F01AtanMagnitude_exact q11EdgeS002G033082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G033082F01AtanArgument = N3.frac (74704763161329401) (3811977832031250) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3811977832031250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3811977832031249 rfl
  have hInt7 : (0 : Int) * 3811977832031250 ≤ (74704763161329401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 74704763161329401 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G033082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G033082F01AtanPositive.lo = N3.frac (78158583121693397530803134353926310902606271902345708090738463878756079208496351763260408820535750490391144974463046172130299304667176329605211454123378647789711808496603) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ed70703d6235bc77
  have hBridge10 : q11EdgeS002G033082F01AtanPositive.hi = N3.frac (78158583121740169728774305195239296730214780465707760642550800513496909668919289155663071035929110995867634239206720005916561660198389900806786157390622658195268071619621) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_94e7b1e4ad4df26f
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1671052402269 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) ≤ (78158583121693397530803134353926310902606271902345708090738463878756079208496351763260408820535750490391144974463046172130299304667176329605211454123378647789711808496603 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 28473007043659626428911686105432163030626298256992640559472573302316658207258542546467032745835241250648121493037006799441688932461893666977192958749415106028751896444928 rfl
  have hInt13 : (78158583121693397530803134353926310902606271902345708090738463878756079208496351763260408820535750490391144974463046172130299304667176329605211454123378647789711808496603 : Int) * 1099511627776 < ((1671052402269 : Int)+1) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 22953429874825903193976194019288541423753808106013028191320834787767865669362748373146841873591500085450403439484597343488762839688429829844508884604184893971248103555071 rfl
  have hBridge14 : (rdn q11EdgeS002G033082F01AtanPositive.lo) = N3.frac (1671052402269) 1099511627776 := root129_rdn_cert (1671052402269 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1671052402271 : Int)-1) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) < (78158583121740169728774305195239296730214780465707760642550800513496909668919289155663071035929110995867634239206720005916561660198389900806786157390622658195268071619621 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 28473145651117473258652242381361230346091828365623803950647616641899572058625239709897291645653373890655820945267190453627908008857048373987138537795263887170034410192895 rfl
  have hInt17 : (78158583121740169728774305195239296730214780465707760642550800513496909668919289155663071035929110995867634239206720005916561660198389900806786157390622658195268071619621 : Int) * 1099511627776 ≤ (1671052402271 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 22953291267368056364235637743359474108288277997381864800145791448184951817996051209716582973773367445442703987254413689302543763293275122834563305558336112829965589807104 rfl
  have hBridge18 : (rup q11EdgeS002G033082F01AtanPositive.hi) = N3.frac (1671052402271) 1099511627776 := root129_rup_cert (1671052402271 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G033082F01AtanValue.lo = N3.frac (1671052402269) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G033082F01AtanValue.hi = N3.frac (1671052402271) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1671052402269 : Int) * 1099511627776 = (1671052402269 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G033082F01AtanPositive.lo) = q11EdgeS002G033082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1671052402271 : Int) * 1099511627776 = (1671052402271 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G033082F01AtanPositive.hi) = q11EdgeS002G033082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G033082F01 : EV := ⟨⟨((1865587763471 : Rat) / 1099511627776), ((466396940869 : Rat) / 274877906944)⟩, ⟨((1494188961513 : Rat) / 1099511627776), ((747094480757 : Rat) / 549755813888)⟩, ⟨((1671052402269 : Rat) / 1099511627776), ((1671052402271 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G033082F01AtU_exact : edge q11EdgeS002G033082F01U q11EdgeS002G033082Y = q11EdgeS002G033082F01 := by
  refine q11Edge082_exact q11EdgeS002G033082F01U q11EdgeS002G033082Y q11EdgeS002G033082F01LogArgument q11EdgeS002G033082F01AtanArgument q11EdgeS002G033082F01LogValue q11EdgeS002G033082F01AtanValue q11EdgeS002G033082F01
    q11EdgeS002G033082F01LogArgument_exact q11EdgeS002G033082F01AtanArgument_exact q11EdgeS002G033082F01LogValue_exact q11EdgeS002G033082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G033082F01U = N3.frac (74704763161329401) (19218764272370000) := rfl
  have hBridge5 : q11EdgeS002G033082Y = N3.frac (3049582265625) (15375011417896) := rfl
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
  have hInt17 : 0 < (19218764272370000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19218764272369999 rfl
  have hInt18 : (0 : Int) * 19218764272370000 ≤ (74704763161329401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 74704763161329401 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G033082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15375011417896 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15375011417895 rfl
  have hInt22 : (0 : Int) * 15375011417896 ≤ (3049582265625 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3049582265625 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G033082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G033082F01LogValue.lo = N3.frac (1494188961513) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G033082F01LogValue.hi = N3.frac (747094480757) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1494188961513 : Int) * (1099511627776 : Int) = (1494188961513 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082F01LogValue.lo) = N3.frac (1494188961513) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (747094480757 : Int) * (549755813888 : Int) = (747094480757 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082F01LogValue.hi) = N3.frac (747094480757) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G033082F01AtanValue.lo = N3.frac (1671052402269) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G033082F01AtanValue.hi = N3.frac (1671052402271) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1494188961513 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (394677333737 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082F01LogValue.lo) - (1 : Rat)) = N3.frac (394677333737) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (21131254788956770921349120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (74704763161329401 : Int) * (394677333737 : Int) * (21131254788956770921349120000 : Int) = (29484276741967547171067301537 : Int) * 19218764272370000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G033082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082F01LogValue.lo) - (1 : Rat))) = N3.frac (29484276741967547171067301537) (21131254788956770921349120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15375011417896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (16905003831165416737079296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (3049582265625 : Int) * (1671052402269 : Int) * (16905003831165416737079296 : Int) = (5096011770889595910703125 : Int) * 15375011417896 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G033082Y * q11EdgeS002G033082F01AtanValue.lo) = N3.frac (5096011770889595910703125) (16905003831165416737079296) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (21131254788956770921349120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (16905003831165416737079296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (21131254788956770921349120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((29484276741967547171067301537 : Int) * 16905003831165416737079296 + (5096011770889595910703125 : Int) * 21131254788956770921349120000) * (21131254788956770921349120000 : Int) = (35854291455579542059446207787 : Int) * 21131254788956770921349120000 * 16905003831165416737079296 := rfl
  have hBridge57 : ((q11EdgeS002G033082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G033082Y * q11EdgeS002G033082F01AtanValue.lo)) = N3.frac (35854291455579542059446207787) (21131254788956770921349120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((747094480757 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (197338666869 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082F01LogValue.hi) - (1 : Rat)) = N3.frac (197338666869) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (10565627394478385460674560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (74704763161329401 : Int) * (197338666869 : Int) * (10565627394478385460674560000 : Int) = (14742138371021125967114315469 : Int) * 19218764272370000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS002G033082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082F01LogValue.hi) - (1 : Rat))) = N3.frac (14742138371021125967114315469) (10565627394478385460674560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15375011417896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (16905003831165416737079296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (3049582265625 : Int) * (1671052402271 : Int) * (16905003831165416737079296 : Int) = (5096011770895695075234375 : Int) * 15375011417896 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G033082Y * q11EdgeS002G033082F01AtanValue.hi) = N3.frac (5096011770895695075234375) (16905003831165416737079296) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (10565627394478385460674560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (16905003831165416737079296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2641406848619596365168640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((14742138371021125967114315469 : Int) * 16905003831165416737079296 + (5096011770895695075234375 : Int) * 10565627394478385460674560000) * (2641406848619596365168640000 : Int) = (4481786431957733847283949961 : Int) * 10565627394478385460674560000 * 16905003831165416737079296 := rfl
  have hBridge77 : ((q11EdgeS002G033082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G033082Y * q11EdgeS002G033082F01AtanValue.hi)) = N3.frac (4481786431957733847283949961) (2641406848619596365168640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (21131254788956770921349120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1865587763471 : Int) * 21131254788956770921349120000 ≤ (35854291455579542059446207787 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13670314764562454220701171712 rfl
  have hInt80 : (35854291455579542059446207787 : Int) * 1099511627776 < ((1865587763471 : Int)+1) * 21131254788956770921349120000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7460940024394316700647948287 rfl
  have hBridge81 : (rdn ((q11EdgeS002G033082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G033082Y * q11EdgeS002G033082F01AtanValue.lo))) = N3.frac (1865587763471) 1099511627776 := root129_rdn_cert (1865587763471 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2641406848619596365168640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1865587763476 : Int)-1) * 2641406848619596365168640000 < (4481786431957733847283949961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2458334907144329290617716735 rfl
  have hInt84 : (4481786431957733847283949961 : Int) * 1099511627776 ≤ (1865587763476 : Int) * 2641406848619596365168640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 183071941475267074550923264 rfl
  have hBridge85 : (rup ((q11EdgeS002G033082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G033082Y * q11EdgeS002G033082F01AtanValue.hi))) = N3.frac (1865587763476) 1099511627776 := root129_rup_cert (1865587763476 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G033082F01.g.lo = N3.frac (1865587763471) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1865587763471 : Int) * 1099511627776 = (1865587763471 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G033082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G033082Y * q11EdgeS002G033082F01AtanValue.lo))) = q11EdgeS002G033082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G033082F01.g.hi = N3.frac (466396940869) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1865587763476 : Int) * 274877906944 = (466396940869 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G033082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G033082Y * q11EdgeS002G033082F01AtanValue.hi))) = q11EdgeS002G033082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G033082F01.l.lo = N3.frac (1494188961513) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1494188961513 : Int) * 1099511627776 = (1494188961513 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082F01LogValue.lo) = q11EdgeS002G033082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G033082F01.l.hi = N3.frac (747094480757) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (747094480757 : Int) * 549755813888 = (747094480757 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082F01LogValue.hi) = q11EdgeS002G033082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G033082F01.a.lo = N3.frac (1671052402269) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1671052402269 : Int) * 1099511627776 = (1671052402269 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G033082F01AtanValue.lo = q11EdgeS002G033082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G033082F01.a.hi = N3.frac (1671052402271) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1671052402271 : Int) * 1099511627776 = (1671052402271 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G033082F01AtanValue.hi = q11EdgeS002G033082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G033082F01_exact : edge (q11EdgeS002G033082X + frequencyEdge 1) q11EdgeS002G033082Y = q11EdgeS002G033082F01 := by
  rw [q11EdgeS002G033082F01U_exact]
  exact q11EdgeS002G033082F01AtU_exact

end Li2Lean.P0.Q11Data
end
