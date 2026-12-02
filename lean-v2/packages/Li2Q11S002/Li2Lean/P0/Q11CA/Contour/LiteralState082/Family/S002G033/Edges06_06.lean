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
def q11EdgeS002G033082P06U : Rat := ((26657852480404401 : Rat) / 19218764272370000)
def q11EdgeS002G033082P06LogArgument : Rat := ((725172273858900743640193476731301 : Rat) / 369360900156925575545416900000000)
def q11EdgeS002G033082P06AtanArgument : Rat := ((8885950826801467 : Rat) / 1270659277343750)
theorem q11EdgeS002G033082P06U_exact : q11EdgeS002G033082X - pinnedEdge 6 = q11EdgeS002G033082P06U := by
  have hBridge1 : q11EdgeS002G033082X = N3.frac (45876616752774401) (19218764272370000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((45876616752774401 : Int) * 32 - (32 : Int) * 19218764272370000) * (19218764272370000 : Int) = (26657852480404401 : Int) * 19218764272370000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G033082X - pinnedEdge 6) = N3.frac (26657852480404401) (19218764272370000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G033082P06U = N3.frac (26657852480404401) (19218764272370000) := rfl
  have hInt9 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (26657852480404401 : Int) * 19218764272370000 = (26657852480404401 : Int) * 19218764272370000 := rfl
  have hBridge12 : (q11EdgeS002G033082X - pinnedEdge 6) = q11EdgeS002G033082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G033082P06LogArgument_exact : q11EdgeS002G033082P06U ^ 2 + q11EdgeS002G033082Y ^ 2 = q11EdgeS002G033082P06LogArgument := by
  have hBridge1 : q11EdgeS002G033082P06U = N3.frac (26657852480404401) (19218764272370000) := rfl
  have hInt2 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (369360900156925575545416900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (26657852480404401 : Int) * (26657852480404401 : Int) * (369360900156925575545416900000000 : Int) = (710641098867003074801692500168801 : Int) * 19218764272370000 * 19218764272370000 := rfl
  have hBridge6 : (q11EdgeS002G033082P06U * q11EdgeS002G033082P06U) = N3.frac (710641098867003074801692500168801) (369360900156925575545416900000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P06U ^ 2) = (q11EdgeS002G033082P06U * q11EdgeS002G033082P06U) := pow_two q11EdgeS002G033082P06U
  have hBridge8 : (q11EdgeS002G033082P06U ^ 2) = N3.frac (710641098867003074801692500168801) (369360900156925575545416900000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((710641098867003074801692500168801 : Int) * 236390976100432368349066816 + (9299951994814508056640625 : Int) * 369360900156925575545416900000000) * (369360900156925575545416900000000 : Int) = (725172273858900743640193476731301 : Int) * 369360900156925575545416900000000 * 236390976100432368349066816 := rfl
  have hBridge21 : ((q11EdgeS002G033082P06U ^ 2) + (q11EdgeS002G033082Y ^ 2)) = N3.frac (725172273858900743640193476731301) (369360900156925575545416900000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G033082P06LogArgument = N3.frac (725172273858900743640193476731301) (369360900156925575545416900000000) := rfl
  have hInt23 : (369360900156925575545416900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (369360900156925575545416900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (725172273858900743640193476731301 : Int) * 369360900156925575545416900000000 = (725172273858900743640193476731301 : Int) * 369360900156925575545416900000000 := rfl
  have hBridge26 : ((q11EdgeS002G033082P06U ^ 2) + (q11EdgeS002G033082Y ^ 2)) = q11EdgeS002G033082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G033082P06AtanArgument_exact : q11EdgeS002G033082P06U / q11EdgeS002G033082Y = q11EdgeS002G033082P06AtanArgument := by
  have hBridge1 : q11EdgeS002G033082P06U = N3.frac (26657852480404401) (19218764272370000) := rfl
  have hBridge2 : q11EdgeS002G033082Y = N3.frac (3049582265625) (15375011417896) := rfl
  have hInt3 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15375011417896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1270659277343750 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3049582265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (26657852480404401 : Int) * 15375011417896 * (1270659277343750 : Int) = (8885950826801467 : Int) * 19218764272370000 * (3049582265625 : Int) := rfl
  have hBridge8 : (q11EdgeS002G033082P06U / q11EdgeS002G033082Y) = N3.frac (8885950826801467) (1270659277343750) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G033082P06AtanArgument = N3.frac (8885950826801467) (1270659277343750) := rfl
  have hInt10 : (1270659277343750 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1270659277343750 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8885950826801467 : Int) * 1270659277343750 = (8885950826801467 : Int) * 1270659277343750 := rfl
  have hBridge13 : (q11EdgeS002G033082P06U / q11EdgeS002G033082Y) = q11EdgeS002G033082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G033082P06LogK : Int := 1
def q11EdgeS002G033082P06LogDown : Rat := ((539672273723 : Rat) / 549755813888)
def q11EdgeS002G033082P06LogUp : Rat := ((1079344547447 : Rat) / 1099511627776)
def q11EdgeS002G033082P06LogY : Rat := ((-10083540165 : Rat) / 1089428087611)
theorem q11EdgeS002G033082P06LogK_exact : logRed q11EdgeS002G033082P06LogArgument = q11EdgeS002G033082P06LogK := by
  have hBridge1 : q11EdgeS002G033082P06LogArgument = N3.frac (725172273858900743640193476731301) (369360900156925575545416900000000) := rfl
  have hInt2 : (369360900156925575545416900000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-142620867988559417929240574041299 : Int) * 725172273858900743640193476731301 + (280009874069109724452677959146367 : Int) * 369360900156925575545416900000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G033082P06LogArgument.num = (725172273858900743640193476731301 : Int) ∧ q11EdgeS002G033082P06LogArgument.den = (369360900156925575545416900000000 : Nat) := N3.canonical hInt2 (-142620867988559417929240574041299) (280009874069109724452677959146367) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 109 ≤ 725172273858900743640193476731301 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (725172273858900743640193476731301 : Nat) < 2 ^ (109 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 725172273858900743640193476731301 = 109 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 108 ≤ 369360900156925575545416900000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (369360900156925575545416900000000 : Nat) < 2 ^ (108 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 369360900156925575545416900000000 = 108 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (369360900156925575545416900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (738721800313851151090833800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (725172273858900743640193476731301 : Int) * 1 * (738721800313851151090833800000000 : Int) = (725172273858900743640193476731301 : Int) * 369360900156925575545416900000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G033082P06LogArgument / pow2z (1 : Int)) = N3.frac (725172273858900743640193476731301) (738721800313851151090833800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (738721800313851151090833800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 738721800313851151090833799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (725172273858900743640193476731301 : Int) * 3 ≤ (4 : Int) * 738721800313851151090833800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 779370379678702373442754769806097 rfl
  have hBridge42 : (q11EdgeS002G033082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (738721800313851151090833800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 738721800313851151090833799999999 rfl
  have hInt45 : (2 : Int) * 738721800313851151090833800000000 ≤ (725172273858900743640193476731301 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 698073220948999928738912830193903 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G033082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (109 : Int) - 108 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G033082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G033082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 725172273858900743640193476731301 : Int) - (Nat.log2 369360900156925575545416900000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G033082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS002G033082P06LogDown_exact : rdn (q11EdgeS002G033082P06LogArgument / pow2z q11EdgeS002G033082P06LogK) = q11EdgeS002G033082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G033082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G033082P06LogK]
  have hBridge8 : pow2z q11EdgeS002G033082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082P06LogArgument = N3.frac (725172273858900743640193476731301) (369360900156925575545416900000000) := rfl
  have hInt10 : (369360900156925575545416900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (738721800313851151090833800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (725172273858900743640193476731301 : Int) * 1 * (738721800313851151090833800000000 : Int) = (725172273858900743640193476731301 : Int) * 369360900156925575545416900000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G033082P06LogArgument / pow2z q11EdgeS002G033082P06LogK) = N3.frac (725172273858900743640193476731301) (738721800313851151090833800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (738721800313851151090833800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1079344547446 : Int) * 738721800313851151090833800000000 ≤ (725172273858900743640193476731301 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 375158146303832160609067480216576 rfl
  have hInt18 : (725172273858900743640193476731301 : Int) * 1099511627776 < ((1079344547446 : Int)+1) * 738721800313851151090833800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 363563654010018990481766319783423 rfl
  have hBridge19 : (rdn (q11EdgeS002G033082P06LogArgument / pow2z q11EdgeS002G033082P06LogK)) = N3.frac (1079344547446) 1099511627776 := root129_rdn_cert (1079344547446 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G033082P06LogDown = N3.frac (539672273723) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1079344547446 : Int) * 549755813888 = (539672273723 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G033082P06LogArgument / pow2z q11EdgeS002G033082P06LogK)) = q11EdgeS002G033082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G033082P06LogUp_exact : rup (q11EdgeS002G033082P06LogArgument / pow2z q11EdgeS002G033082P06LogK) = q11EdgeS002G033082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G033082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G033082P06LogK]
  have hBridge8 : pow2z q11EdgeS002G033082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082P06LogArgument = N3.frac (725172273858900743640193476731301) (369360900156925575545416900000000) := rfl
  have hInt10 : (369360900156925575545416900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (738721800313851151090833800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (725172273858900743640193476731301 : Int) * 1 * (738721800313851151090833800000000 : Int) = (725172273858900743640193476731301 : Int) * 369360900156925575545416900000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G033082P06LogArgument / pow2z q11EdgeS002G033082P06LogK) = N3.frac (725172273858900743640193476731301) (738721800313851151090833800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (738721800313851151090833800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1079344547447 : Int)-1) * 738721800313851151090833800000000 < (725172273858900743640193476731301 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 375158146303832160609067480216575 rfl
  have hInt18 : (725172273858900743640193476731301 : Int) * 1099511627776 ≤ (1079344547447 : Int) * 738721800313851151090833800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 363563654010018990481766319783424 rfl
  have hBridge19 : (rup (q11EdgeS002G033082P06LogArgument / pow2z q11EdgeS002G033082P06LogK)) = N3.frac (1079344547447) 1099511627776 := root129_rup_cert (1079344547447 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G033082P06LogUp = N3.frac (1079344547447) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1079344547447 : Int) * 1099511627776 = (1079344547447 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G033082P06LogArgument / pow2z q11EdgeS002G033082P06LogK)) = q11EdgeS002G033082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G033082P06LogY_exact : logCoordinate q11EdgeS002G033082P06LogDown = q11EdgeS002G033082P06LogY := by
  have hBridge1 : q11EdgeS002G033082P06LogDown = N3.frac (539672273723) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((539672273723 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-10083540165 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G033082P06LogDown - (1 : Rat)) = N3.frac (-10083540165) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((539672273723 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1089428087611 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G033082P06LogDown + (1 : Rat)) = N3.frac (1089428087611) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1089428087611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1089428087611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-10083540165 : Int) * 549755813888 * (1089428087611 : Int) = (-10083540165 : Int) * 549755813888 * (1089428087611 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G033082P06LogDown - (1 : Rat)) / (q11EdgeS002G033082P06LogDown + (1 : Rat))) = N3.frac (-10083540165) (1089428087611) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G033082P06LogDown = ((q11EdgeS002G033082P06LogDown - (1 : Rat)) / (q11EdgeS002G033082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G033082P06LogDown = N3.frac (-10083540165) (1089428087611) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G033082P06LogY = N3.frac (-10083540165) (1089428087611) := rfl
  have hInt23 : (1089428087611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1089428087611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-10083540165 : Int) * 1089428087611 = (-10083540165 : Int) * 1089428087611 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G033082P06LogDown = q11EdgeS002G033082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G033082P06LogH0 : Rat := ((181337994418141226988902015966964506701065337002517054782625288322181364247725727859817937176865087824943747388723387781052 : Rat) / 181332815889240547409377746622727417387941186556410872694530191799869275767157514222789269185829808798613711701237605426277)
def q11EdgeS002G033082P06LogH1 : Rat := ((152792344176428018453934513793211442263978757791996772247452331129441258102285691271874152196020557 : Rat) / 458353470793569012701673315631083997252696216785874072436396184452739910374446759101243731037282311)
def q11EdgeS002G033082P06LogH2 : Rat := ((128738578715837358166388335812696712005635029934771225019940919235414546272 : Rat) / 643653503942945070990611811364637546638034457221267838032887262303122206985)
def q11EdgeS002G033082P06LogH3 : Rat := ((15495867579534308914148514977393490532378707975751 : Rat) / 108463845360416165387230200205250652813792476092157)
def q11EdgeS002G033082P06LogH4 : Rat := ((13056304238873700122605556 : Rat) / 117498502249500308477044779)
def q11EdgeS002G033082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G033082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G033082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G033082P06LogP1 : Rat := ((101677782259168227225 : Rat) / 1186853558075760691687321)
def q11EdgeS002G033082P06LogP2 : Rat := ((10338371405142825085388199902949231200625 : Rat) / 1408621368317093056977015587081177309270032157041)
def q11EdgeS002G033082P06LogP3 : Rat := ((1051182676646523237360731000412812106866016313192639562015625 : Rat) / 1671827282968688496079511198349707913345544044730565813072434447540577161)
def q11EdgeS002G033082P06LogP4 : Rat := ((106881923310674831582408497407164360615972766814727627879266974549739979000390625 : Rat) / 1984214159279519535505079288446251070357992280458329317906476988972900044911024931174215285875681)
def q11EdgeS002G033082P06LogP5 : Rat := ((10867516925823912385348845253951474865671061057166981131136499096767117868031598825833715863759765625 : Rat) / 2354971634925201914407503202892563862181054370862478866162729763634665919053993691205055443971815698683294957158929940601)
def q11EdgeS002G033082P06LogP6 : Rat := ((1104985019681749029908065077107593987637640096989427749220511247965955635755969341054947497819022822634821830312744140625 : Rat) / 2795006464078467235948911127687895314820139366125369903568297763071257020279634951969096203770664734663890989730580125420902410727953600994819921)
theorem q11EdgeS002G033082P06LogH6_exact : hsum (q11EdgeS002G033082P06LogY ^ 2) 6 0 = q11EdgeS002G033082P06LogH6 := by
  have hBridge1 : q11EdgeS002G033082P06LogY = N3.frac (-10083540165) (1089428087611) := rfl
  have hInt2 : (1089428087611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1089428087611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1186853558075760691687321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-10083540165 : Int) * (-10083540165 : Int) * (1186853558075760691687321 : Int) = (101677782259168227225 : Int) * 1089428087611 * 1089428087611 := rfl
  have hBridge6 : (q11EdgeS002G033082P06LogY * q11EdgeS002G033082P06LogY) = N3.frac (101677782259168227225) (1186853558075760691687321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P06LogY ^ 2) = (q11EdgeS002G033082P06LogY * q11EdgeS002G033082P06LogY) := pow_two q11EdgeS002G033082P06LogY
  have hBridge8 : (q11EdgeS002G033082P06LogY ^ 2) = N3.frac (101677782259168227225) (1186853558075760691687321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G033082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G033082P06LogH5_exact : hsum (q11EdgeS002G033082P06LogY ^ 2) 5 1 = q11EdgeS002G033082P06LogH5 := by
  have hBridge1 : q11EdgeS002G033082P06LogY = N3.frac (-10083540165) (1089428087611) := rfl
  have hInt2 : (1089428087611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1089428087611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1186853558075760691687321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-10083540165 : Int) * (-10083540165 : Int) * (1186853558075760691687321 : Int) = (101677782259168227225 : Int) * 1089428087611 * 1089428087611 := rfl
  have hBridge6 : (q11EdgeS002G033082P06LogY * q11EdgeS002G033082P06LogY) = N3.frac (101677782259168227225) (1186853558075760691687321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P06LogY ^ 2) = (q11EdgeS002G033082P06LogY * q11EdgeS002G033082P06LogY) := pow_two q11EdgeS002G033082P06LogY
  have hBridge8 : (q11EdgeS002G033082P06LogY ^ 2) = N3.frac (101677782259168227225) (1186853558075760691687321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G033082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1186853558075760691687321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (101677782259168227225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1186853558075760691687321 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G033082P06LogY ^ 2) * q11EdgeS002G033082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G033082P06LogY ^ 2) * q11EdgeS002G033082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G033082P06LogY ^ 2) * q11EdgeS002G033082P06LogH6)) = q11EdgeS002G033082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G033082P06LogY ^ 2) 5 0 q11EdgeS002G033082P06LogH6 q11EdgeS002G033082P06LogH5 q11EdgeS002G033082P06LogH6_exact hBridge32
theorem q11EdgeS002G033082P06LogH4_exact : hsum (q11EdgeS002G033082P06LogY ^ 2) 4 2 = q11EdgeS002G033082P06LogH4 := by
  have hBridge1 : q11EdgeS002G033082P06LogY = N3.frac (-10083540165) (1089428087611) := rfl
  have hInt2 : (1089428087611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1089428087611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1186853558075760691687321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-10083540165 : Int) * (-10083540165 : Int) * (1186853558075760691687321 : Int) = (101677782259168227225 : Int) * 1089428087611 * 1089428087611 := rfl
  have hBridge6 : (q11EdgeS002G033082P06LogY * q11EdgeS002G033082P06LogY) = N3.frac (101677782259168227225) (1186853558075760691687321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P06LogY ^ 2) = (q11EdgeS002G033082P06LogY * q11EdgeS002G033082P06LogY) := pow_two q11EdgeS002G033082P06LogY
  have hBridge8 : (q11EdgeS002G033082P06LogY ^ 2) = N3.frac (101677782259168227225) (1186853558075760691687321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082P06LogH4 = N3.frac (13056304238873700122605556) (117498502249500308477044779) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G033082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1186853558075760691687321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13055389138833367608560531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (101677782259168227225 : Int) * (1 : Int) * (13055389138833367608560531 : Int) = (101677782259168227225 : Int) * 1186853558075760691687321 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G033082P06LogY ^ 2) * q11EdgeS002G033082P06LogH5) = N3.frac (101677782259168227225) (13055389138833367608560531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13055389138833367608560531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (117498502249500308477044779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13055389138833367608560531 + (101677782259168227225 : Int) * 9) * (117498502249500308477044779 : Int) = (13056304238873700122605556 : Int) * 9 * 13055389138833367608560531 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G033082P06LogY ^ 2) * q11EdgeS002G033082P06LogH5)) = N3.frac (13056304238873700122605556) (117498502249500308477044779) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (117498502249500308477044779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (117498502249500308477044779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13056304238873700122605556 : Int) * 117498502249500308477044779 = (13056304238873700122605556 : Int) * 117498502249500308477044779 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G033082P06LogY ^ 2) * q11EdgeS002G033082P06LogH5)) = q11EdgeS002G033082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G033082P06LogY ^ 2) 4 1 q11EdgeS002G033082P06LogH5 q11EdgeS002G033082P06LogH4 q11EdgeS002G033082P06LogH5_exact hBridge32
theorem q11EdgeS002G033082P06LogH3_exact : hsum (q11EdgeS002G033082P06LogY ^ 2) 3 3 = q11EdgeS002G033082P06LogH3 := by
  have hBridge1 : q11EdgeS002G033082P06LogY = N3.frac (-10083540165) (1089428087611) := rfl
  have hInt2 : (1089428087611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1089428087611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1186853558075760691687321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-10083540165 : Int) * (-10083540165 : Int) * (1186853558075760691687321 : Int) = (101677782259168227225 : Int) * 1089428087611 * 1089428087611 := rfl
  have hBridge6 : (q11EdgeS002G033082P06LogY * q11EdgeS002G033082P06LogY) = N3.frac (101677782259168227225) (1186853558075760691687321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P06LogY ^ 2) = (q11EdgeS002G033082P06LogY * q11EdgeS002G033082P06LogY) := pow_two q11EdgeS002G033082P06LogY
  have hBridge8 : (q11EdgeS002G033082P06LogY ^ 2) = N3.frac (101677782259168227225) (1186853558075760691687321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082P06LogH3 = N3.frac (15495867579534308914148514977393490532378707975751) (108463845360416165387230200205250652813792476092157) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G033082P06LogH4 = N3.frac (13056304238873700122605556) (117498502249500308477044779) := rfl
  have hInt19 : (1186853558075760691687321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (117498502249500308477044779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15494835051488023626747171457892950401970353727451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (101677782259168227225 : Int) * (13056304238873700122605556 : Int) * (15494835051488023626747171457892950401970353727451 : Int) = (147504006612183914477645642934304344050606900 : Int) * 1186853558075760691687321 * 117498502249500308477044779 := rfl
  have hBridge23 : ((q11EdgeS002G033082P06LogY ^ 2) * q11EdgeS002G033082P06LogH4) = N3.frac (147504006612183914477645642934304344050606900) (15494835051488023626747171457892950401970353727451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15494835051488023626747171457892950401970353727451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (108463845360416165387230200205250652813792476092157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15494835051488023626747171457892950401970353727451 + (147504006612183914477645642934304344050606900 : Int) * 7) * (108463845360416165387230200205250652813792476092157 : Int) = (15495867579534308914148514977393490532378707975751 : Int) * 7 * 15494835051488023626747171457892950401970353727451 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G033082P06LogY ^ 2) * q11EdgeS002G033082P06LogH4)) = N3.frac (15495867579534308914148514977393490532378707975751) (108463845360416165387230200205250652813792476092157) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (108463845360416165387230200205250652813792476092157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (108463845360416165387230200205250652813792476092157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15495867579534308914148514977393490532378707975751 : Int) * 108463845360416165387230200205250652813792476092157 = (15495867579534308914148514977393490532378707975751 : Int) * 108463845360416165387230200205250652813792476092157 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G033082P06LogY ^ 2) * q11EdgeS002G033082P06LogH4)) = q11EdgeS002G033082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G033082P06LogY ^ 2) 3 2 q11EdgeS002G033082P06LogH4 q11EdgeS002G033082P06LogH3 q11EdgeS002G033082P06LogH4_exact hBridge32
theorem q11EdgeS002G033082P06LogH2_exact : hsum (q11EdgeS002G033082P06LogY ^ 2) 2 4 = q11EdgeS002G033082P06LogH2 := by
  have hBridge1 : q11EdgeS002G033082P06LogY = N3.frac (-10083540165) (1089428087611) := rfl
  have hInt2 : (1089428087611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1089428087611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1186853558075760691687321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-10083540165 : Int) * (-10083540165 : Int) * (1186853558075760691687321 : Int) = (101677782259168227225 : Int) * 1089428087611 * 1089428087611 := rfl
  have hBridge6 : (q11EdgeS002G033082P06LogY * q11EdgeS002G033082P06LogY) = N3.frac (101677782259168227225) (1186853558075760691687321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P06LogY ^ 2) = (q11EdgeS002G033082P06LogY * q11EdgeS002G033082P06LogY) := pow_two q11EdgeS002G033082P06LogY
  have hBridge8 : (q11EdgeS002G033082P06LogY ^ 2) = N3.frac (101677782259168227225) (1186853558075760691687321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082P06LogH2 = N3.frac (128738578715837358166388335812696712005635029934771225019940919235414546272) (643653503942945070990611811364637546638034457221267838032887262303122206985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G033082P06LogH3 = N3.frac (15495867579534308914148514977393490532378707975751) (108463845360416165387230200205250652813792476092157) := rfl
  have hInt19 : (1186853558075760691687321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (108463845360416165387230200205250652813792476092157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (128730700788589014198122362272927509327606891444253567606577452460624441397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (101677782259168227225 : Int) * (15495867579534308914148514977393490532378707975751 : Int) * (128730700788589014198122362272927509327606891444253567606577452460624441397 : Int) = (1575585449668793653194707953840535605627698103531482672693354958020975 : Int) * 1186853558075760691687321 * 108463845360416165387230200205250652813792476092157 := rfl
  have hBridge23 : ((q11EdgeS002G033082P06LogY ^ 2) * q11EdgeS002G033082P06LogH3) = N3.frac (1575585449668793653194707953840535605627698103531482672693354958020975) (128730700788589014198122362272927509327606891444253567606577452460624441397) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (128730700788589014198122362272927509327606891444253567606577452460624441397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (643653503942945070990611811364637546638034457221267838032887262303122206985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 128730700788589014198122362272927509327606891444253567606577452460624441397 + (1575585449668793653194707953840535605627698103531482672693354958020975 : Int) * 5) * (643653503942945070990611811364637546638034457221267838032887262303122206985 : Int) = (128738578715837358166388335812696712005635029934771225019940919235414546272 : Int) * 5 * 128730700788589014198122362272927509327606891444253567606577452460624441397 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G033082P06LogY ^ 2) * q11EdgeS002G033082P06LogH3)) = N3.frac (128738578715837358166388335812696712005635029934771225019940919235414546272) (643653503942945070990611811364637546638034457221267838032887262303122206985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (643653503942945070990611811364637546638034457221267838032887262303122206985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (643653503942945070990611811364637546638034457221267838032887262303122206985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (128738578715837358166388335812696712005635029934771225019940919235414546272 : Int) * 643653503942945070990611811364637546638034457221267838032887262303122206985 = (128738578715837358166388335812696712005635029934771225019940919235414546272 : Int) * 643653503942945070990611811364637546638034457221267838032887262303122206985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G033082P06LogY ^ 2) * q11EdgeS002G033082P06LogH3)) = q11EdgeS002G033082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G033082P06LogY ^ 2) 2 3 q11EdgeS002G033082P06LogH3 q11EdgeS002G033082P06LogH2 q11EdgeS002G033082P06LogH3_exact hBridge32
theorem q11EdgeS002G033082P06LogH1_exact : hsum (q11EdgeS002G033082P06LogY ^ 2) 1 5 = q11EdgeS002G033082P06LogH1 := by
  have hBridge1 : q11EdgeS002G033082P06LogY = N3.frac (-10083540165) (1089428087611) := rfl
  have hInt2 : (1089428087611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1089428087611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1186853558075760691687321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-10083540165 : Int) * (-10083540165 : Int) * (1186853558075760691687321 : Int) = (101677782259168227225 : Int) * 1089428087611 * 1089428087611 := rfl
  have hBridge6 : (q11EdgeS002G033082P06LogY * q11EdgeS002G033082P06LogY) = N3.frac (101677782259168227225) (1186853558075760691687321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P06LogY ^ 2) = (q11EdgeS002G033082P06LogY * q11EdgeS002G033082P06LogY) := pow_two q11EdgeS002G033082P06LogY
  have hBridge8 : (q11EdgeS002G033082P06LogY ^ 2) = N3.frac (101677782259168227225) (1186853558075760691687321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082P06LogH1 = N3.frac (152792344176428018453934513793211442263978757791996772247452331129441258102285691271874152196020557) (458353470793569012701673315631083997252696216785874072436396184452739910374446759101243731037282311) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G033082P06LogH2 = N3.frac (128738578715837358166388335812696712005635029934771225019940919235414546272) (643653503942945070990611811364637546638034457221267838032887262303122206985) := rfl
  have hInt19 : (1186853558075760691687321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (643653503942945070990611811364637546638034457221267838032887262303122206985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (152784490264523004233891105210361332417565405595291357478798728150913303458148919700414577012427437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (101677782259168227225 : Int) * (128738578715837358166388335812696712005635029934771225019940919235414546272 : Int) * (152784490264523004233891105210361332417565405595291357478798728150913303458148919700414577012427437 : Int) = (2617970635004740014469527616703282137784065568471589551200992842651548045590523819858394531040 : Int) * 1186853558075760691687321 * 643653503942945070990611811364637546638034457221267838032887262303122206985 := rfl
  have hBridge23 : ((q11EdgeS002G033082P06LogY ^ 2) * q11EdgeS002G033082P06LogH2) = N3.frac (2617970635004740014469527616703282137784065568471589551200992842651548045590523819858394531040) (152784490264523004233891105210361332417565405595291357478798728150913303458148919700414577012427437) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (152784490264523004233891105210361332417565405595291357478798728150913303458148919700414577012427437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (458353470793569012701673315631083997252696216785874072436396184452739910374446759101243731037282311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 152784490264523004233891105210361332417565405595291357478798728150913303458148919700414577012427437 + (2617970635004740014469527616703282137784065568471589551200992842651548045590523819858394531040 : Int) * 3) * (458353470793569012701673315631083997252696216785874072436396184452739910374446759101243731037282311 : Int) = (152792344176428018453934513793211442263978757791996772247452331129441258102285691271874152196020557 : Int) * 3 * 152784490264523004233891105210361332417565405595291357478798728150913303458148919700414577012427437 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G033082P06LogY ^ 2) * q11EdgeS002G033082P06LogH2)) = N3.frac (152792344176428018453934513793211442263978757791996772247452331129441258102285691271874152196020557) (458353470793569012701673315631083997252696216785874072436396184452739910374446759101243731037282311) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (458353470793569012701673315631083997252696216785874072436396184452739910374446759101243731037282311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (458353470793569012701673315631083997252696216785874072436396184452739910374446759101243731037282311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (152792344176428018453934513793211442263978757791996772247452331129441258102285691271874152196020557 : Int) * 458353470793569012701673315631083997252696216785874072436396184452739910374446759101243731037282311 = (152792344176428018453934513793211442263978757791996772247452331129441258102285691271874152196020557 : Int) * 458353470793569012701673315631083997252696216785874072436396184452739910374446759101243731037282311 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G033082P06LogY ^ 2) * q11EdgeS002G033082P06LogH2)) = q11EdgeS002G033082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G033082P06LogY ^ 2) 1 4 q11EdgeS002G033082P06LogH2 q11EdgeS002G033082P06LogH1 q11EdgeS002G033082P06LogH2_exact hBridge32
theorem q11EdgeS002G033082P06LogH0_exact : hsum (q11EdgeS002G033082P06LogY ^ 2) 0 6 = q11EdgeS002G033082P06LogH0 := by
  have hBridge1 : q11EdgeS002G033082P06LogY = N3.frac (-10083540165) (1089428087611) := rfl
  have hInt2 : (1089428087611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1089428087611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1186853558075760691687321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-10083540165 : Int) * (-10083540165 : Int) * (1186853558075760691687321 : Int) = (101677782259168227225 : Int) * 1089428087611 * 1089428087611 := rfl
  have hBridge6 : (q11EdgeS002G033082P06LogY * q11EdgeS002G033082P06LogY) = N3.frac (101677782259168227225) (1186853558075760691687321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P06LogY ^ 2) = (q11EdgeS002G033082P06LogY * q11EdgeS002G033082P06LogY) := pow_two q11EdgeS002G033082P06LogY
  have hBridge8 : (q11EdgeS002G033082P06LogY ^ 2) = N3.frac (101677782259168227225) (1186853558075760691687321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082P06LogH0 = N3.frac (181337994418141226988902015966964506701065337002517054782625288322181364247725727859817937176865087824943747388723387781052) (181332815889240547409377746622727417387941186556410872694530191799869275767157514222789269185829808798613711701237605426277) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G033082P06LogH1 = N3.frac (152792344176428018453934513793211442263978757791996772247452331129441258102285691271874152196020557) (458353470793569012701673315631083997252696216785874072436396184452739910374446759101243731037282311) := rfl
  have hInt19 : (1186853558075760691687321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (458353470793569012701673315631083997252696216785874072436396184452739910374446759101243731037282311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (181332815889240547409377746622727417387941186556410872694530191799869275767157514222789269185829808798613711701237605426277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (101677782259168227225 : Int) * (152792344176428018453934513793211442263978757791996772247452331129441258102285691271874152196020557 : Int) * (181332815889240547409377746622727417387941186556410872694530191799869275767157514222789269185829808798613711701237605426277 : Int) = (5178528900679579524269344237089313124150446106182088095096522312088480568213637028667991035279026330035687485782354775 : Int) * 1186853558075760691687321 * 458353470793569012701673315631083997252696216785874072436396184452739910374446759101243731037282311 := rfl
  have hBridge23 : ((q11EdgeS002G033082P06LogY ^ 2) * q11EdgeS002G033082P06LogH1) = N3.frac (5178528900679579524269344237089313124150446106182088095096522312088480568213637028667991035279026330035687485782354775) (181332815889240547409377746622727417387941186556410872694530191799869275767157514222789269185829808798613711701237605426277) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (181332815889240547409377746622727417387941186556410872694530191799869275767157514222789269185829808798613711701237605426277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (181332815889240547409377746622727417387941186556410872694530191799869275767157514222789269185829808798613711701237605426277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 181332815889240547409377746622727417387941186556410872694530191799869275767157514222789269185829808798613711701237605426277 + (5178528900679579524269344237089313124150446106182088095096522312088480568213637028667991035279026330035687485782354775 : Int) * 1) * (181332815889240547409377746622727417387941186556410872694530191799869275767157514222789269185829808798613711701237605426277 : Int) = (181337994418141226988902015966964506701065337002517054782625288322181364247725727859817937176865087824943747388723387781052 : Int) * 1 * 181332815889240547409377746622727417387941186556410872694530191799869275767157514222789269185829808798613711701237605426277 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G033082P06LogY ^ 2) * q11EdgeS002G033082P06LogH1)) = N3.frac (181337994418141226988902015966964506701065337002517054782625288322181364247725727859817937176865087824943747388723387781052) (181332815889240547409377746622727417387941186556410872694530191799869275767157514222789269185829808798613711701237605426277) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (181332815889240547409377746622727417387941186556410872694530191799869275767157514222789269185829808798613711701237605426277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (181332815889240547409377746622727417387941186556410872694530191799869275767157514222789269185829808798613711701237605426277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (181337994418141226988902015966964506701065337002517054782625288322181364247725727859817937176865087824943747388723387781052 : Int) * 181332815889240547409377746622727417387941186556410872694530191799869275767157514222789269185829808798613711701237605426277 = (181337994418141226988902015966964506701065337002517054782625288322181364247725727859817937176865087824943747388723387781052 : Int) * 181332815889240547409377746622727417387941186556410872694530191799869275767157514222789269185829808798613711701237605426277 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G033082P06LogY ^ 2) * q11EdgeS002G033082P06LogH1)) = q11EdgeS002G033082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G033082P06LogY ^ 2) 0 5 q11EdgeS002G033082P06LogH1 q11EdgeS002G033082P06LogH0 q11EdgeS002G033082P06LogH1_exact hBridge32
theorem q11EdgeS002G033082P06LogP0_exact : (q11EdgeS002G033082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G033082P06LogP0 := by
  have hBridge1 : q11EdgeS002G033082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G033082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G033082P06LogP1_exact : (q11EdgeS002G033082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G033082P06LogP1 := by
  have hBridge1 : q11EdgeS002G033082P06LogP1 = N3.frac (101677782259168227225) (1186853558075760691687321) := rfl
  have hBridge2 : q11EdgeS002G033082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G033082P06LogY = N3.frac (-10083540165) (1089428087611) := rfl
  have hInt4 : (1089428087611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1089428087611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1186853558075760691687321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-10083540165 : Int) * (-10083540165 : Int) * (1186853558075760691687321 : Int) = (101677782259168227225 : Int) * 1089428087611 * 1089428087611 := rfl
  have hBridge8 : (q11EdgeS002G033082P06LogY * q11EdgeS002G033082P06LogY) = N3.frac (101677782259168227225) (1186853558075760691687321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082P06LogY ^ 2) = (q11EdgeS002G033082P06LogY * q11EdgeS002G033082P06LogY) := pow_two q11EdgeS002G033082P06LogY
  have hBridge10 : (q11EdgeS002G033082P06LogY ^ 2) = N3.frac (101677782259168227225) (1186853558075760691687321) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1186853558075760691687321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1186853558075760691687321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (101677782259168227225 : Int) * (1186853558075760691687321 : Int) = (101677782259168227225 : Int) * 1 * 1186853558075760691687321 := rfl
  have hBridge15 : (q11EdgeS002G033082P06LogP0 * (q11EdgeS002G033082P06LogY ^ 2)) = N3.frac (101677782259168227225) (1186853558075760691687321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1186853558075760691687321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1186853558075760691687321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (101677782259168227225 : Int) * 1186853558075760691687321 = (101677782259168227225 : Int) * 1186853558075760691687321 := rfl
  have hBridge19 : (q11EdgeS002G033082P06LogP0 * (q11EdgeS002G033082P06LogY ^ 2)) = q11EdgeS002G033082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082P06LogY ^ 2) 0 q11EdgeS002G033082P06LogP0 q11EdgeS002G033082P06LogP1 q11EdgeS002G033082P06LogP0_exact hBridge19
theorem q11EdgeS002G033082P06LogP2_exact : (q11EdgeS002G033082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G033082P06LogP2 := by
  have hBridge1 : q11EdgeS002G033082P06LogP2 = N3.frac (10338371405142825085388199902949231200625) (1408621368317093056977015587081177309270032157041) := rfl
  have hBridge2 : q11EdgeS002G033082P06LogP1 = N3.frac (101677782259168227225) (1186853558075760691687321) := rfl
  have hBridge3 : q11EdgeS002G033082P06LogY = N3.frac (-10083540165) (1089428087611) := rfl
  have hInt4 : (1089428087611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1089428087611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1186853558075760691687321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-10083540165 : Int) * (-10083540165 : Int) * (1186853558075760691687321 : Int) = (101677782259168227225 : Int) * 1089428087611 * 1089428087611 := rfl
  have hBridge8 : (q11EdgeS002G033082P06LogY * q11EdgeS002G033082P06LogY) = N3.frac (101677782259168227225) (1186853558075760691687321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082P06LogY ^ 2) = (q11EdgeS002G033082P06LogY * q11EdgeS002G033082P06LogY) := pow_two q11EdgeS002G033082P06LogY
  have hBridge10 : (q11EdgeS002G033082P06LogY ^ 2) = N3.frac (101677782259168227225) (1186853558075760691687321) := hBridge9.trans hBridge8
  have hInt11 : (1186853558075760691687321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1186853558075760691687321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1408621368317093056977015587081177309270032157041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (101677782259168227225 : Int) * (101677782259168227225 : Int) * (1408621368317093056977015587081177309270032157041 : Int) = (10338371405142825085388199902949231200625 : Int) * 1186853558075760691687321 * 1186853558075760691687321 := rfl
  have hBridge15 : (q11EdgeS002G033082P06LogP1 * (q11EdgeS002G033082P06LogY ^ 2)) = N3.frac (10338371405142825085388199902949231200625) (1408621368317093056977015587081177309270032157041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1408621368317093056977015587081177309270032157041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1408621368317093056977015587081177309270032157041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10338371405142825085388199902949231200625 : Int) * 1408621368317093056977015587081177309270032157041 = (10338371405142825085388199902949231200625 : Int) * 1408621368317093056977015587081177309270032157041 := rfl
  have hBridge19 : (q11EdgeS002G033082P06LogP1 * (q11EdgeS002G033082P06LogY ^ 2)) = q11EdgeS002G033082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082P06LogY ^ 2) 1 q11EdgeS002G033082P06LogP1 q11EdgeS002G033082P06LogP2 q11EdgeS002G033082P06LogP1_exact hBridge19
theorem q11EdgeS002G033082P06LogP3_exact : (q11EdgeS002G033082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G033082P06LogP3 := by
  have hBridge1 : q11EdgeS002G033082P06LogP3 = N3.frac (1051182676646523237360731000412812106866016313192639562015625) (1671827282968688496079511198349707913345544044730565813072434447540577161) := rfl
  have hBridge2 : q11EdgeS002G033082P06LogP2 = N3.frac (10338371405142825085388199902949231200625) (1408621368317093056977015587081177309270032157041) := rfl
  have hBridge3 : q11EdgeS002G033082P06LogY = N3.frac (-10083540165) (1089428087611) := rfl
  have hInt4 : (1089428087611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1089428087611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1186853558075760691687321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-10083540165 : Int) * (-10083540165 : Int) * (1186853558075760691687321 : Int) = (101677782259168227225 : Int) * 1089428087611 * 1089428087611 := rfl
  have hBridge8 : (q11EdgeS002G033082P06LogY * q11EdgeS002G033082P06LogY) = N3.frac (101677782259168227225) (1186853558075760691687321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082P06LogY ^ 2) = (q11EdgeS002G033082P06LogY * q11EdgeS002G033082P06LogY) := pow_two q11EdgeS002G033082P06LogY
  have hBridge10 : (q11EdgeS002G033082P06LogY ^ 2) = N3.frac (101677782259168227225) (1186853558075760691687321) := hBridge9.trans hBridge8
  have hInt11 : (1408621368317093056977015587081177309270032157041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1186853558075760691687321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1671827282968688496079511198349707913345544044730565813072434447540577161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10338371405142825085388199902949231200625 : Int) * (101677782259168227225 : Int) * (1671827282968688496079511198349707913345544044730565813072434447540577161 : Int) = (1051182676646523237360731000412812106866016313192639562015625 : Int) * 1408621368317093056977015587081177309270032157041 * 1186853558075760691687321 := rfl
  have hBridge15 : (q11EdgeS002G033082P06LogP2 * (q11EdgeS002G033082P06LogY ^ 2)) = N3.frac (1051182676646523237360731000412812106866016313192639562015625) (1671827282968688496079511198349707913345544044730565813072434447540577161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1671827282968688496079511198349707913345544044730565813072434447540577161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1671827282968688496079511198349707913345544044730565813072434447540577161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1051182676646523237360731000412812106866016313192639562015625 : Int) * 1671827282968688496079511198349707913345544044730565813072434447540577161 = (1051182676646523237360731000412812106866016313192639562015625 : Int) * 1671827282968688496079511198349707913345544044730565813072434447540577161 := rfl
  have hBridge19 : (q11EdgeS002G033082P06LogP2 * (q11EdgeS002G033082P06LogY ^ 2)) = q11EdgeS002G033082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082P06LogY ^ 2) 2 q11EdgeS002G033082P06LogP2 q11EdgeS002G033082P06LogP3 q11EdgeS002G033082P06LogP2_exact hBridge19
theorem q11EdgeS002G033082P06LogP4_exact : (q11EdgeS002G033082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G033082P06LogP4 := by
  have hBridge1 : q11EdgeS002G033082P06LogP4 = N3.frac (106881923310674831582408497407164360615972766814727627879266974549739979000390625) (1984214159279519535505079288446251070357992280458329317906476988972900044911024931174215285875681) := rfl
  have hBridge2 : q11EdgeS002G033082P06LogP3 = N3.frac (1051182676646523237360731000412812106866016313192639562015625) (1671827282968688496079511198349707913345544044730565813072434447540577161) := rfl
  have hBridge3 : q11EdgeS002G033082P06LogY = N3.frac (-10083540165) (1089428087611) := rfl
  have hInt4 : (1089428087611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1089428087611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1186853558075760691687321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-10083540165 : Int) * (-10083540165 : Int) * (1186853558075760691687321 : Int) = (101677782259168227225 : Int) * 1089428087611 * 1089428087611 := rfl
  have hBridge8 : (q11EdgeS002G033082P06LogY * q11EdgeS002G033082P06LogY) = N3.frac (101677782259168227225) (1186853558075760691687321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082P06LogY ^ 2) = (q11EdgeS002G033082P06LogY * q11EdgeS002G033082P06LogY) := pow_two q11EdgeS002G033082P06LogY
  have hBridge10 : (q11EdgeS002G033082P06LogY ^ 2) = N3.frac (101677782259168227225) (1186853558075760691687321) := hBridge9.trans hBridge8
  have hInt11 : (1671827282968688496079511198349707913345544044730565813072434447540577161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1186853558075760691687321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1984214159279519535505079288446251070357992280458329317906476988972900044911024931174215285875681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1051182676646523237360731000412812106866016313192639562015625 : Int) * (101677782259168227225 : Int) * (1984214159279519535505079288446251070357992280458329317906476988972900044911024931174215285875681 : Int) = (106881923310674831582408497407164360615972766814727627879266974549739979000390625 : Int) * 1671827282968688496079511198349707913345544044730565813072434447540577161 * 1186853558075760691687321 := rfl
  have hBridge15 : (q11EdgeS002G033082P06LogP3 * (q11EdgeS002G033082P06LogY ^ 2)) = N3.frac (106881923310674831582408497407164360615972766814727627879266974549739979000390625) (1984214159279519535505079288446251070357992280458329317906476988972900044911024931174215285875681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1984214159279519535505079288446251070357992280458329317906476988972900044911024931174215285875681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1984214159279519535505079288446251070357992280458329317906476988972900044911024931174215285875681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (106881923310674831582408497407164360615972766814727627879266974549739979000390625 : Int) * 1984214159279519535505079288446251070357992280458329317906476988972900044911024931174215285875681 = (106881923310674831582408497407164360615972766814727627879266974549739979000390625 : Int) * 1984214159279519535505079288446251070357992280458329317906476988972900044911024931174215285875681 := rfl
  have hBridge19 : (q11EdgeS002G033082P06LogP3 * (q11EdgeS002G033082P06LogY ^ 2)) = q11EdgeS002G033082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082P06LogY ^ 2) 3 q11EdgeS002G033082P06LogP3 q11EdgeS002G033082P06LogP4 q11EdgeS002G033082P06LogP3_exact hBridge19
theorem q11EdgeS002G033082P06LogP5_exact : (q11EdgeS002G033082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G033082P06LogP5 := by
  have hBridge1 : q11EdgeS002G033082P06LogP5 = N3.frac (10867516925823912385348845253951474865671061057166981131136499096767117868031598825833715863759765625) (2354971634925201914407503202892563862181054370862478866162729763634665919053993691205055443971815698683294957158929940601) := rfl
  have hBridge2 : q11EdgeS002G033082P06LogP4 = N3.frac (106881923310674831582408497407164360615972766814727627879266974549739979000390625) (1984214159279519535505079288446251070357992280458329317906476988972900044911024931174215285875681) := rfl
  have hBridge3 : q11EdgeS002G033082P06LogY = N3.frac (-10083540165) (1089428087611) := rfl
  have hInt4 : (1089428087611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1089428087611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1186853558075760691687321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-10083540165 : Int) * (-10083540165 : Int) * (1186853558075760691687321 : Int) = (101677782259168227225 : Int) * 1089428087611 * 1089428087611 := rfl
  have hBridge8 : (q11EdgeS002G033082P06LogY * q11EdgeS002G033082P06LogY) = N3.frac (101677782259168227225) (1186853558075760691687321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082P06LogY ^ 2) = (q11EdgeS002G033082P06LogY * q11EdgeS002G033082P06LogY) := pow_two q11EdgeS002G033082P06LogY
  have hBridge10 : (q11EdgeS002G033082P06LogY ^ 2) = N3.frac (101677782259168227225) (1186853558075760691687321) := hBridge9.trans hBridge8
  have hInt11 : (1984214159279519535505079288446251070357992280458329317906476988972900044911024931174215285875681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1186853558075760691687321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2354971634925201914407503202892563862181054370862478866162729763634665919053993691205055443971815698683294957158929940601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (106881923310674831582408497407164360615972766814727627879266974549739979000390625 : Int) * (101677782259168227225 : Int) * (2354971634925201914407503202892563862181054370862478866162729763634665919053993691205055443971815698683294957158929940601 : Int) = (10867516925823912385348845253951474865671061057166981131136499096767117868031598825833715863759765625 : Int) * 1984214159279519535505079288446251070357992280458329317906476988972900044911024931174215285875681 * 1186853558075760691687321 := rfl
  have hBridge15 : (q11EdgeS002G033082P06LogP4 * (q11EdgeS002G033082P06LogY ^ 2)) = N3.frac (10867516925823912385348845253951474865671061057166981131136499096767117868031598825833715863759765625) (2354971634925201914407503202892563862181054370862478866162729763634665919053993691205055443971815698683294957158929940601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2354971634925201914407503202892563862181054370862478866162729763634665919053993691205055443971815698683294957158929940601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2354971634925201914407503202892563862181054370862478866162729763634665919053993691205055443971815698683294957158929940601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10867516925823912385348845253951474865671061057166981131136499096767117868031598825833715863759765625 : Int) * 2354971634925201914407503202892563862181054370862478866162729763634665919053993691205055443971815698683294957158929940601 = (10867516925823912385348845253951474865671061057166981131136499096767117868031598825833715863759765625 : Int) * 2354971634925201914407503202892563862181054370862478866162729763634665919053993691205055443971815698683294957158929940601 := rfl
  have hBridge19 : (q11EdgeS002G033082P06LogP4 * (q11EdgeS002G033082P06LogY ^ 2)) = q11EdgeS002G033082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082P06LogY ^ 2) 4 q11EdgeS002G033082P06LogP4 q11EdgeS002G033082P06LogP5 q11EdgeS002G033082P06LogP4_exact hBridge19
theorem q11EdgeS002G033082P06LogP6_exact : (q11EdgeS002G033082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G033082P06LogP6 := by
  have hBridge1 : q11EdgeS002G033082P06LogP6 = N3.frac (1104985019681749029908065077107593987637640096989427749220511247965955635755969341054947497819022822634821830312744140625) (2795006464078467235948911127687895314820139366125369903568297763071257020279634951969096203770664734663890989730580125420902410727953600994819921) := rfl
  have hBridge2 : q11EdgeS002G033082P06LogP5 = N3.frac (10867516925823912385348845253951474865671061057166981131136499096767117868031598825833715863759765625) (2354971634925201914407503202892563862181054370862478866162729763634665919053993691205055443971815698683294957158929940601) := rfl
  have hBridge3 : q11EdgeS002G033082P06LogY = N3.frac (-10083540165) (1089428087611) := rfl
  have hInt4 : (1089428087611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1089428087611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1186853558075760691687321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-10083540165 : Int) * (-10083540165 : Int) * (1186853558075760691687321 : Int) = (101677782259168227225 : Int) * 1089428087611 * 1089428087611 := rfl
  have hBridge8 : (q11EdgeS002G033082P06LogY * q11EdgeS002G033082P06LogY) = N3.frac (101677782259168227225) (1186853558075760691687321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082P06LogY ^ 2) = (q11EdgeS002G033082P06LogY * q11EdgeS002G033082P06LogY) := pow_two q11EdgeS002G033082P06LogY
  have hBridge10 : (q11EdgeS002G033082P06LogY ^ 2) = N3.frac (101677782259168227225) (1186853558075760691687321) := hBridge9.trans hBridge8
  have hInt11 : (2354971634925201914407503202892563862181054370862478866162729763634665919053993691205055443971815698683294957158929940601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1186853558075760691687321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2795006464078467235948911127687895314820139366125369903568297763071257020279634951969096203770664734663890989730580125420902410727953600994819921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10867516925823912385348845253951474865671061057166981131136499096767117868031598825833715863759765625 : Int) * (101677782259168227225 : Int) * (2795006464078467235948911127687895314820139366125369903568297763071257020279634951969096203770664734663890989730580125420902410727953600994819921 : Int) = (1104985019681749029908065077107593987637640096989427749220511247965955635755969341054947497819022822634821830312744140625 : Int) * 2354971634925201914407503202892563862181054370862478866162729763634665919053993691205055443971815698683294957158929940601 * 1186853558075760691687321 := rfl
  have hBridge15 : (q11EdgeS002G033082P06LogP5 * (q11EdgeS002G033082P06LogY ^ 2)) = N3.frac (1104985019681749029908065077107593987637640096989427749220511247965955635755969341054947497819022822634821830312744140625) (2795006464078467235948911127687895314820139366125369903568297763071257020279634951969096203770664734663890989730580125420902410727953600994819921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2795006464078467235948911127687895314820139366125369903568297763071257020279634951969096203770664734663890989730580125420902410727953600994819921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2795006464078467235948911127687895314820139366125369903568297763071257020279634951969096203770664734663890989730580125420902410727953600994819921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1104985019681749029908065077107593987637640096989427749220511247965955635755969341054947497819022822634821830312744140625 : Int) * 2795006464078467235948911127687895314820139366125369903568297763071257020279634951969096203770664734663890989730580125420902410727953600994819921 = (1104985019681749029908065077107593987637640096989427749220511247965955635755969341054947497819022822634821830312744140625 : Int) * 2795006464078467235948911127687895314820139366125369903568297763071257020279634951969096203770664734663890989730580125420902410727953600994819921 := rfl
  have hBridge19 : (q11EdgeS002G033082P06LogP5 * (q11EdgeS002G033082P06LogY ^ 2)) = q11EdgeS002G033082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082P06LogY ^ 2) 5 q11EdgeS002G033082P06LogP5 q11EdgeS002G033082P06LogP6 q11EdgeS002G033082P06LogP5_exact hBridge19
def q11EdgeS002G033082P06LogPositive : QI := ⟨((23180283141 : Rat) / 34359738368), ((370884530257 : Rat) / 549755813888)⟩
theorem q11EdgeS002G033082P06LogPositive_exact : logPos q11EdgeS002G033082P06LogArgument q11EdgeS002G033082P06LogK = q11EdgeS002G033082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G033082P06LogArgument q11EdgeS002G033082P06LogK q11EdgeS002G033082P06LogDown q11EdgeS002G033082P06LogUp q11EdgeS002G033082P06LogY q11EdgeS002G033082P06LogH0 q11EdgeS002G033082P06LogP6 q11EdgeS002G033082P06LogPositive
    q11EdgeS002G033082P06LogDown_exact q11EdgeS002G033082P06LogUp_exact q11EdgeS002G033082P06LogY_exact q11EdgeS002G033082P06LogH0_exact q11EdgeS002G033082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G033082P06LogDown = N3.frac (539672273723) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G033082P06LogUp = N3.frac (1079344547447) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G033082P06LogY = N3.frac (-10083540165) (1089428087611) := rfl
  have hBridge7 : q11EdgeS002G033082P06LogH0 = N3.frac (181337994418141226988902015966964506701065337002517054782625288322181364247725727859817937176865087824943747388723387781052) (181332815889240547409377746622727417387941186556410872694530191799869275767157514222789269185829808798613711701237605426277) := rfl
  have hBridge8 : q11EdgeS002G033082P06LogP6 = N3.frac (1104985019681749029908065077107593987637640096989427749220511247965955635755969341054947497819022822634821830312744140625) (2795006464078467235948911127687895314820139366125369903568297763071257020279634951969096203770664734663890989730580125420902410727953600994819921) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (539672273723 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 539672273722 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G033082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1089428087611 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1089428087610 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-10083540165 : Int) * 1 < (0 : Int) * 1089428087611 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10083540164 rfl
  have hBridge16 : q11EdgeS002G033082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G033082P06LogY) = N3.frac (10083540165) (1089428087611) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-10083540165) (1089428087611))
  have hInt18 : (1089428087611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (181332815889240547409377746622727417387941186556410872694530191799869275767157514222789269185829808798613711701237605426277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (197549062835332883955357178830698444233881755762692879611569605432632619138809995641141846523370859579591517366601777861465948557554247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-10083540165 : Int) * (181337994418141226988902015966964506701065337002517054782625288322181364247725727859817937176865087824943747388723387781052 : Int) * (197549062835332883955357178830698444233881755762692879611569605432632619138809995641141846523370859579591517366601777861465948557554247 : Int) = (-1828528950155872866984975487252357916449603973954141427998107438941421246806437386778333659110365821869072765659806148765108067953580 : Int) * 1089428087611 * 181332815889240547409377746622727417387941186556410872694530191799869275767157514222789269185829808798613711701237605426277 := rfl
  have hBridge22 : (q11EdgeS002G033082P06LogY * q11EdgeS002G033082P06LogH0) = N3.frac (-1828528950155872866984975487252357916449603973954141427998107438941421246806437386778333659110365821869072765659806148765108067953580) (197549062835332883955357178830698444233881755762692879611569605432632619138809995641141846523370859579591517366601777861465948557554247) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (197549062835332883955357178830698444233881755762692879611569605432632619138809995641141846523370859579591517366601777861465948557554247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (197549062835332883955357178830698444233881755762692879611569605432632619138809995641141846523370859579591517366601777861465948557554247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1828528950155872866984975487252357916449603973954141427998107438941421246806437386778333659110365821869072765659806148765108067953580 : Int) * (197549062835332883955357178830698444233881755762692879611569605432632619138809995641141846523370859579591517366601777861465948557554247 : Int) = (-3657057900311745733969950974504715832899207947908282855996214877882842493612874773556667318220731643738145531319612297530216135907160 : Int) * 1 * 197549062835332883955357178830698444233881755762692879611569605432632619138809995641141846523370859579591517366601777861465948557554247 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G033082P06LogY * q11EdgeS002G033082P06LogH0)) = N3.frac (-3657057900311745733969950974504715832899207947908282855996214877882842493612874773556667318220731643738145531319612297530216135907160) (197549062835332883955357178830698444233881755762692879611569605432632619138809995641141846523370859579591517366601777861465948557554247) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1089428087611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2795006464078467235948911127687895314820139366125369903568297763071257020279634951969096203770664734663890989730580125420902410727953600994819921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3044958547021387728303943360734821224898071216066459488914386116949328713525100950172886316045955249107121501798359946162898239765214141911327613652356098731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10083540165 : Int) * (1104985019681749029908065077107593987637640096989427749220511247965955635755969341054947497819022822634821830312744140625 : Int) * (3044958547021387728303943360734821224898071216066459488914386116949328713525100950172886316045955249107121501798359946162898239765214141911327613652356098731 : Int) = (11142160827684231860527760462448246000856657383807390289630572610698988205753426989036146566224366533089897053577370053360595703125 : Int) * 1089428087611 * 2795006464078467235948911127687895314820139366125369903568297763071257020279634951969096203770664734663890989730580125420902410727953600994819921 := rfl
  have hBridge32 : ((-q11EdgeS002G033082P06LogY) * q11EdgeS002G033082P06LogP6) = N3.frac (11142160827684231860527760462448246000856657383807390289630572610698988205753426989036146566224366533089897053577370053360595703125) (3044958547021387728303943360734821224898071216066459488914386116949328713525100950172886316045955249107121501798359946162898239765214141911327613652356098731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1089428087611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1089428087611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1186853558075760691687321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-10083540165 : Int) * (-10083540165 : Int) * (1186853558075760691687321 : Int) = (101677782259168227225 : Int) * 1089428087611 * 1089428087611 := rfl
  have hBridge37 : (q11EdgeS002G033082P06LogY * q11EdgeS002G033082P06LogY) = N3.frac (101677782259168227225) (1186853558075760691687321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G033082P06LogY ^ 2) = (q11EdgeS002G033082P06LogY * q11EdgeS002G033082P06LogY) := pow_two q11EdgeS002G033082P06LogY
  have hBridge39 : (q11EdgeS002G033082P06LogY ^ 2) = N3.frac (101677782259168227225) (1186853558075760691687321) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1186853558075760691687321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1186853558075760691687321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1186853558075760691687321 - (101677782259168227225 : Int) * 1) * (1186853558075760691687321 : Int) = (1186751880293501523460096 : Int) * 1 * 1186853558075760691687321 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G033082P06LogY ^ 2)) = N3.frac (1186751880293501523460096) (1186853558075760691687321) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3044958547021387728303943360734821224898071216066459488914386116949328713525100950172886316045955249107121501798359946162898239765214141911327613652356098731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1186853558075760691687321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3044697685325329628053589627480422012724048083594032515040783714865951232013743118022975472361951281966813561887186989123992258672892744551496385937073504256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1186751880293501523460096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (11142160827684231860527760462448246000856657383807390289630572610698988205753426989036146566224366533089897053577370053360595703125 : Int) * 1186853558075760691687321 * (3044697685325329628053589627480422012724048083594032515040783714865951232013743118022975472361951281966813561887186989123992258672892744551496385937073504256 : Int) = (11142160827684231860527760462448246000856657383807390289630572610698988205753426989036146566224366533089897053577370053360595703125 : Int) * 3044958547021387728303943360734821224898071216066459488914386116949328713525100950172886316045955249107121501798359946162898239765214141911327613652356098731 * (1186751880293501523460096 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G033082P06LogY) * q11EdgeS002G033082P06LogP6) / ((1 : Rat) - (q11EdgeS002G033082P06LogY ^ 2))) = N3.frac (11142160827684231860527760462448246000856657383807390289630572610698988205753426989036146566224366533089897053577370053360595703125) (3044697685325329628053589627480422012724048083594032515040783714865951232013743118022975472361951281966813561887186989123992258672892744551496385937073504256) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3044697685325329628053589627480422012724048083594032515040783714865951232013743118022975472361951281966813561887186989123992258672892744551496385937073504256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1522348842662664814026794813740211006362024041797016257520391857432975616006871559011487736180975640983406780943593494561996129336446372275748192968536752128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (11142160827684231860527760462448246000856657383807390289630572610698988205753426989036146566224366533089897053577370053360595703125 : Int) * (1522348842662664814026794813740211006362024041797016257520391857432975616006871559011487736180975640983406780943593494561996129336446372275748192968536752128 : Int) = (11142160827684231860527760462448246000856657383807390289630572610698988205753426989036146566224366533089897053577370053360595703125 : Int) * 1 * 3044697685325329628053589627480422012724048083594032515040783714865951232013743118022975472361951281966813561887186989123992258672892744551496385937073504256 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G033082P06LogY) * q11EdgeS002G033082P06LogP6) / ((1 : Rat) - (q11EdgeS002G033082P06LogY ^ 2)))) = N3.frac (11142160827684231860527760462448246000856657383807390289630572610698988205753426989036146566224366533089897053577370053360595703125) (1522348842662664814026794813740211006362024041797016257520391857432975616006871559011487736180975640983406780943593494561996129336446372275748192968536752128) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS002G033082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G033082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS002G033082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G033082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1079344547447 : Int) * 549755813888 - (539672273723 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS002G033082P06LogUp - q11EdgeS002G033082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1079344547446 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (539672273723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (1079344547446 : Int) = (1 : Int) * 1099511627776 * (539672273723 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G033082P06LogUp - q11EdgeS002G033082P06LogDown) / q11EdgeS002G033082P06LogDown) = N3.frac (1) (1079344547446) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (197549062835332883955357178830698444233881755762692879611569605432632619138809995641141846523370859579591517366601777861465948557554247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1522348842662664814026794813740211006362024041797016257520391857432975616006871559011487736180975640983406780943593494561996129336446372275748192968536752128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (10656441898638653698187563696181477044534168292579113802642743002030829312048100913080414153266829486883847466605154461933972905355124605930237350779757264896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-3657057900311745733969950974504715832899207947908282855996214877882842493612874773556667318220731643738145531319612297530216135907160 : Int) * 1522348842662664814026794813740211006362024041797016257520391857432975616006871559011487736180975640983406780943593494561996129336446372275748192968536752128 - (11142160827684231860527760462448246000856657383807390289630572610698988205753426989036146566224366533089897053577370053360595703125 : Int) * 197549062835332883955357178830698444233881755762692879611569605432632619138809995641141846523370859579591517366601777861465948557554247) * (10656441898638653698187563696181477044534168292579113802642743002030829312048100913080414153266829486883847466605154461933972905355124605930237350779757264896 : Int) = (-197273651797144040954277188991128975427259737962275488091524594258507223326517250033182367839348474351178615574056583932402075791408172746735317609216316755 : Int) * 197549062835332883955357178830698444233881755762692879611569605432632619138809995641141846523370859579591517366601777861465948557554247 * 1522348842662664814026794813740211006362024041797016257520391857432975616006871559011487736180975640983406780943593494561996129336446372275748192968536752128 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G033082P06LogY * q11EdgeS002G033082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G033082P06LogY) * q11EdgeS002G033082P06LogP6) / ((1 : Rat) - (q11EdgeS002G033082P06LogY ^ 2))))) = N3.frac (-197273651797144040954277188991128975427259737962275488091524594258507223326517250033182367839348474351178615574056583932402075791408172746735317609216316755) (10656441898638653698187563696181477044534168292579113802642743002030829312048100913080414153266829486883847466605154461933972905355124605930237350779757264896) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G033082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (10656441898638653698187563696181477044534168292579113802642743002030829312048100913080414153266829486883847466605154461933972905355124605930237350779757264896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (5081387471503569459050924156275499841944774767198140050240870953574576049827623802700240208276190513078616841604783278433786823918878844227904010190848000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-197273651797144040954277188991128975427259737962275488091524594258507223326517250033182367839348474351178615574056583932402075791408172746735317609216316755 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 10656441898638653698187563696181477044534168292579113802642743002030829312048100913080414153266829486883847466605154461933972905355124605930237350779757264896) * (5081387471503569459050924156275499841944774767198140050240870953574576049827623802700240208276190513078616841604783278433786823918878844227904010190848000000000000000000000 : Int) = (3428081991694025642947439000222866674511941324601230489886442054861232085210193682065877403016898583258012839245417460274316491845417000348849145197219933982275457950756241 : Int) * 10656441898638653698187563696181477044534168292579113802642743002030829312048100913080414153266829486883847466605154461933972905355124605930237350779757264896 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G033082P06LogY * q11EdgeS002G033082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G033082P06LogY) * q11EdgeS002G033082P06LogP6) / ((1 : Rat) - (q11EdgeS002G033082P06LogY ^ 2))))) + ((q11EdgeS002G033082P06LogK : Rat) * L2.lo)) = N3.frac (3428081991694025642947439000222866674511941324601230489886442054861232085210193682065877403016898583258012839245417460274316491845417000348849145197219933982275457950756241) (5081387471503569459050924156275499841944774767198140050240870953574576049827623802700240208276190513078616841604783278433786823918878844227904010190848000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (197549062835332883955357178830698444233881755762692879611569605432632619138809995641141846523370859579591517366601777861465948557554247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1522348842662664814026794813740211006362024041797016257520391857432975616006871559011487736180975640983406780943593494561996129336446372275748192968536752128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (10656441898638653698187563696181477044534168292579113802642743002030829312048100913080414153266829486883847466605154461933972905355124605930237350779757264896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-3657057900311745733969950974504715832899207947908282855996214877882842493612874773556667318220731643738145531319612297530216135907160 : Int) * 1522348842662664814026794813740211006362024041797016257520391857432975616006871559011487736180975640983406780943593494561996129336446372275748192968536752128 + (11142160827684231860527760462448246000856657383807390289630572610698988205753426989036146566224366533089897053577370053360595703125 : Int) * 197549062835332883955357178830698444233881755762692879611569605432632619138809995641141846523370859579591517366601777861465948557554247) * (10656441898638653698187563696181477044534168292579113802642743002030829312048100913080414153266829486883847466605154461933972905355124605930237350779757264896 : Int) = (-197273651797144040954277033000877387848013690573629013816080582265303850023053195205165818053513593803200769068004656791270612532849422663554570560876473005 : Int) * 197549062835332883955357178830698444233881755762692879611569605432632619138809995641141846523370859579591517366601777861465948557554247 * 1522348842662664814026794813740211006362024041797016257520391857432975616006871559011487736180975640983406780943593494561996129336446372275748192968536752128 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G033082P06LogY * q11EdgeS002G033082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G033082P06LogY) * q11EdgeS002G033082P06LogP6) / ((1 : Rat) - (q11EdgeS002G033082P06LogY ^ 2))))) = N3.frac (-197273651797144040954277033000877387848013690573629013816080582265303850023053195205165818053513593803200769068004656791270612532849422663554570560876473005) (10656441898638653698187563696181477044534168292579113802642743002030829312048100913080414153266829486883847466605154461933972905355124605930237350779757264896) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (10656441898638653698187563696181477044534168292579113802642743002030829312048100913080414153266829486883847466605154461933972905355124605930237350779757264896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1079344547446 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (10656441898638653698187563696181477044534168292579113802642743002030829312048100913080414153266829486883847466605154461933972905355124605930237350779757264896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-197273651797144040954277033000877387848013690573629013816080582265303850023053195205165818053513593803200769068004656791270612532849422663554570560876473005 : Int) * 1079344547446 + (1 : Int) * 10656441898638653698187563696181477044534168292579113802642743002030829312048100913080414153266829486883847466605154461933972905355124605930237350779757264896) * (10656441898638653698187563696181477044534168292579113802642743002030829312048100913080414153266829486883847466605154461933972905355124605930237350779757264896 : Int) = (-197273651787270973152290661860669420347485128085511464246546613336445590956164106851606398526105805783827048147873702596319971909484150603367645590858656429 : Int) * 10656441898638653698187563696181477044534168292579113802642743002030829312048100913080414153266829486883847466605154461933972905355124605930237350779757264896 * 1079344547446 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G033082P06LogY * q11EdgeS002G033082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G033082P06LogY) * q11EdgeS002G033082P06LogP6) / ((1 : Rat) - (q11EdgeS002G033082P06LogY ^ 2))))) + ((q11EdgeS002G033082P06LogUp - q11EdgeS002G033082P06LogDown) / q11EdgeS002G033082P06LogDown)) = N3.frac (-197273651787270973152290661860669420347485128085511464246546613336445590956164106851606398526105805783827048147873702596319971909484150603367645590858656429) (10656441898638653698187563696181477044534168292579113802642743002030829312048100913080414153266829486883847466605154461933972905355124605930237350779757264896) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G033082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (10656441898638653698187563696181477044534168292579113802642743002030829312048100913080414153266829486883847466605154461933972905355124605930237350779757264896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (5081387471503569459050924156275499841944774767198140050240870953574576049827623802700240208276190513078616841604783278433786823918878844227904010190848000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-197273651787270973152290661860669420347485128085511464246546613336445590956164106851606398526105805783827048147873702596319971909484150603367645590858656429 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 10656441898638653698187563696181477044534168292579113802642743002030829312048100913080414153266829486883847466605154461933972905355124605930237350779757264896) * (5081387471503569459050924156275499841944774767198140050240870953574576049827623802700240208276190513078616841604783278433786823918878844227904010190848000000000000000000000 : Int) = (3428081991698733488545966416942826986772551034137280094726488054967395465915548318345749724443905671671457349504783357845387139728130879269071258293320161782611455222665839 : Int) * 10656441898638653698187563696181477044534168292579113802642743002030829312048100913080414153266829486883847466605154461933972905355124605930237350779757264896 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G033082P06LogY * q11EdgeS002G033082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G033082P06LogY) * q11EdgeS002G033082P06LogP6) / ((1 : Rat) - (q11EdgeS002G033082P06LogY ^ 2))))) + ((q11EdgeS002G033082P06LogUp - q11EdgeS002G033082P06LogDown) / q11EdgeS002G033082P06LogDown)) + ((q11EdgeS002G033082P06LogK : Rat) * L2.hi)) = N3.frac (3428081991698733488545966416942826986772551034137280094726488054967395465915548318345749724443905671671457349504783357845387139728130879269071258293320161782611455222665839) (5081387471503569459050924156275499841944774767198140050240870953574576049827623802700240208276190513078616841604783278433786823918878844227904010190848000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (5081387471503569459050924156275499841944774767198140050240870953574576049827623802700240208276190513078616841604783278433786823918878844227904010190848000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (741769060512 : Int) * 5081387471503569459050924156275499841944774767198140050240870953574576049827623802700240208276190513078616841604783278433786823918878844227904010190848000000000000000000000 ≤ (3428081991694025642947439000222866674511941324601230489886442054861232085210193682065877403016898583258012839245417460274316491845417000348849145197219933982275457950756241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2440356716683562979666377267068506110092670406632482595932739197046182802157853807008690608473094880235560445668178257965145835781531829878867382132770703851835792100950016 rfl
  have hInt115 : (3428081991694025642947439000222866674511941324601230489886442054861232085210193682065877403016898583258012839245417460274316491845417000348849145197219933982275457950756241 : Int) * 1099511627776 < ((741769060512 : Int)+1) * 5081387471503569459050924156275499841944774767198140050240870953574576049827623802700240208276190513078616841604783278433786823918878844227904010190848000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2641030754820006479384546889206993731852104360565657454308131756528393247669769995691549599803095632843056395936605020468640988137347014349036628058077296148164207899049983 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G033082P06LogY * q11EdgeS002G033082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G033082P06LogY) * q11EdgeS002G033082P06LogP6) / ((1 : Rat) - (q11EdgeS002G033082P06LogY ^ 2))))) + ((q11EdgeS002G033082P06LogK : Rat) * L2.lo))) = N3.frac (741769060512) 1099511627776 := root129_rdn_cert (741769060512 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (5081387471503569459050924156275499841944774767198140050240870953574576049827623802700240208276190513078616841604783278433786823918878844227904010190848000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((741769060514 : Int)-1) * 5081387471503569459050924156275499841944774767198140050240870953574576049827623802700240208276190513078616841604783278433786823918878844227904010190848000000000000000000000 < (3428081991698733488545966416942826986772551034137280094726488054967395465915548318345749724443905671671457349504783357845387139728130879269071258293320161782611455222665839 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2535300222534950466943294794573238326360346409794888233137435773019273927761071241964897349553627125483473592014567680149023955903041799414491958333762984017453168998744063 rfl
  have hInt119 : (3428081991698733488545966416942826986772551034137280094726488054967395465915548318345749724443905671671457349504783357845387139728130879269071258293320161782611455222665839 : Int) * 1099511627776 ≤ (741769060514 : Int) * 5081387471503569459050924156275499841944774767198140050240870953574576049827623802700240208276190513078616841604783278433786823918878844227904010190848000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2546087248968618992107629361702261515584428357403251817103435180555302122066552560735342858722563387595143249590215598284762868015837044813412051857085015982546831001255936 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G033082P06LogY * q11EdgeS002G033082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G033082P06LogY) * q11EdgeS002G033082P06LogP6) / ((1 : Rat) - (q11EdgeS002G033082P06LogY ^ 2))))) + ((q11EdgeS002G033082P06LogUp - q11EdgeS002G033082P06LogDown) / q11EdgeS002G033082P06LogDown)) + ((q11EdgeS002G033082P06LogK : Rat) * L2.hi))) = N3.frac (741769060514) 1099511627776 := root129_rup_cert (741769060514 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G033082P06LogPositive.lo = N3.frac (23180283141) (34359738368) := rfl
  have hBridge122 : q11EdgeS002G033082P06LogPositive.hi = N3.frac (370884530257) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (741769060512 : Int) * 34359738368 = (23180283141 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G033082P06LogY * q11EdgeS002G033082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G033082P06LogY) * q11EdgeS002G033082P06LogP6) / ((1 : Rat) - (q11EdgeS002G033082P06LogY ^ 2))))) + ((q11EdgeS002G033082P06LogK : Rat) * L2.lo))) = q11EdgeS002G033082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (741769060514 : Int) * 549755813888 = (370884530257 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G033082P06LogY * q11EdgeS002G033082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G033082P06LogY) * q11EdgeS002G033082P06LogP6) / ((1 : Rat) - (q11EdgeS002G033082P06LogY ^ 2))))) + ((q11EdgeS002G033082P06LogUp - q11EdgeS002G033082P06LogDown) / q11EdgeS002G033082P06LogDown)) + ((q11EdgeS002G033082P06LogK : Rat) * L2.hi))) = q11EdgeS002G033082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G033082P06LogValue : QI := ⟨((23180283141 : Rat) / 34359738368), ((370884530257 : Rat) / 549755813888)⟩
theorem q11EdgeS002G033082P06LogValue_exact : logI q11EdgeS002G033082P06LogArgument = q11EdgeS002G033082P06LogValue := by
  refine q11LogI082_exact q11EdgeS002G033082P06LogArgument q11EdgeS002G033082P06LogK q11EdgeS002G033082P06LogPositive q11EdgeS002G033082P06LogValue q11EdgeS002G033082P06LogK_exact q11EdgeS002G033082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G033082P06LogArgument = N3.frac (725172273858900743640193476731301) (369360900156925575545416900000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (369360900156925575545416900000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 369360900156925575545416899999999 rfl
  have hInt7 : (0 : Int) * 369360900156925575545416900000000 < (725172273858900743640193476731301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 725172273858900743640193476731300 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G033082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G033082P06LogPositive.lo = N3.frac (23180283141) (34359738368) := rfl
  have hBridge10 : q11EdgeS002G033082P06LogPositive.hi = N3.frac (370884530257) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G033082P06LogValue.lo = N3.frac (23180283141) (34359738368) := rfl
  have hBridge12 : q11EdgeS002G033082P06LogValue.hi = N3.frac (370884530257) (549755813888) := rfl
  have hInt13 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (23180283141 : Int) * 34359738368 = (23180283141 : Int) * 34359738368 := rfl
  have hBridge16 : q11EdgeS002G033082P06LogPositive.lo = q11EdgeS002G033082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (370884530257 : Int) * 549755813888 = (370884530257 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G033082P06LogPositive.hi = q11EdgeS002G033082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G033082P06AtanMagnitude : Rat := ((8885950826801467 : Rat) / 1270659277343750)
def q11EdgeS002G033082P06AtanReduced : Rat := ((1270659277343750 : Rat) / 8885950826801467)
def q11EdgeS002G033082P06AtanRatio : Rat := ((-3803313717426467 : Rat) / 36814462584549618)
def q11EdgeS002G033082P06AtanDown : Rat := ((-113590892351 : Rat) / 1099511627776)
def q11EdgeS002G033082P06AtanUp : Rat := ((-56795446175 : Rat) / 549755813888)
def q11EdgeS002G033082P06AtanIndex : Nat := 1
theorem q11EdgeS002G033082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G033082P06AtanArgument = q11EdgeS002G033082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS002G033082P06AtanArgument = N3.frac (8885950826801467) (1270659277343750) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1270659277343750 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1270659277343749 rfl
  have hInt5 : (0 : Int) * 1270659277343750 ≤ (8885950826801467 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8885950826801467 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G033082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G033082P06AtanMagnitude = N3.frac (8885950826801467) (1270659277343750) := rfl
  have hInt8 : (1270659277343750 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1270659277343750 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8885950826801467 : Int) * 1270659277343750 = (8885950826801467 : Int) * 1270659277343750 := rfl
  have hBridge11 : q11EdgeS002G033082P06AtanArgument = q11EdgeS002G033082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G033082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS002G033082P06AtanMagnitude = q11EdgeS002G033082P06AtanReduced := by
  have hBridge1 : q11EdgeS002G033082P06AtanMagnitude = N3.frac (8885950826801467) (1270659277343750) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1270659277343750 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1270659277343749 rfl
  have hInt5 : (1 : Int) * 1270659277343750 < (8885950826801467 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7615291549457716 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G033082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1270659277343750 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8885950826801467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8885950826801467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1270659277343750 * (8885950826801467 : Int) = (1270659277343750 : Int) * 1 * (8885950826801467 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G033082P06AtanMagnitude) = N3.frac (1270659277343750) (8885950826801467) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G033082P06AtanReduced = N3.frac (1270659277343750) (8885950826801467) := rfl
  have hInt14 : (8885950826801467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8885950826801467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1270659277343750 : Int) * 8885950826801467 = (1270659277343750 : Int) * 8885950826801467 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G033082P06AtanMagnitude) = q11EdgeS002G033082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G033082P06AtanIndex_exact : atIdx q11EdgeS002G033082P06AtanReduced = q11EdgeS002G033082P06AtanIndex := by
  have hBridge1 : q11EdgeS002G033082P06AtanReduced = N3.frac (1270659277343750) (8885950826801467) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (8885950826801467 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8885950826801466 rfl
  have hInt12 : (1 : Int) * 8885950826801467 ≤ (1270659277343750 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1279323391948533 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G033082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8885950826801467 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8885950826801466 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (1270659277343750 : Int) * 8 < (3 : Int) * 8885950826801467 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16492578261654400 rfl
  have hBridge25 : q11EdgeS002G033082P06AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS002G033082P06AtanIndex]
theorem q11EdgeS002G033082P06AtanRatio_exact : (q11EdgeS002G033082P06AtanReduced - (q11EdgeS002G033082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS002G033082P06AtanReduced * ((q11EdgeS002G033082P06AtanIndex : Rat) / 4)) = q11EdgeS002G033082P06AtanRatio := by
  have hBridge1 : q11EdgeS002G033082P06AtanReduced = N3.frac (1270659277343750) (8885950826801467) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS002G033082P06AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS002G033082P06AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS002G033082P06AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G033082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8885950826801467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35543803307205868 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1270659277343750 : Int) * 4 - (1 : Int) * 8885950826801467) * (35543803307205868 : Int) = (-3803313717426467 : Int) * 8885950826801467 * 4 := rfl
  have hBridge16 : (q11EdgeS002G033082P06AtanReduced - ((q11EdgeS002G033082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (-3803313717426467) (35543803307205868) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8885950826801467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17771901653602934 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1270659277343750 : Int) * (1 : Int) * (17771901653602934 : Int) = (635329638671875 : Int) * 8885950826801467 * 4 := rfl
  have hBridge22 : (q11EdgeS002G033082P06AtanReduced * ((q11EdgeS002G033082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (635329638671875) (17771901653602934) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (17771901653602934 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17771901653602934 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 17771901653602934 + (635329638671875 : Int) * 1) * (17771901653602934 : Int) = (18407231292274809 : Int) * 1 * 17771901653602934 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G033082P06AtanReduced * ((q11EdgeS002G033082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (18407231292274809) (17771901653602934) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (35543803307205868 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (17771901653602934 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (36814462584549618 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18407231292274809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-3803313717426467 : Int) * 17771901653602934 * (36814462584549618 : Int) = (-3803313717426467 : Int) * 35543803307205868 * (18407231292274809 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G033082P06AtanReduced - ((q11EdgeS002G033082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G033082P06AtanReduced * ((q11EdgeS002G033082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-3803313717426467) (36814462584549618) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G033082P06AtanRatio = N3.frac (-3803313717426467) (36814462584549618) := rfl
  have hInt35 : (36814462584549618 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (36814462584549618 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-3803313717426467 : Int) * 36814462584549618 = (-3803313717426467 : Int) * 36814462584549618 := rfl
  have hBridge38 : ((q11EdgeS002G033082P06AtanReduced - ((q11EdgeS002G033082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G033082P06AtanReduced * ((q11EdgeS002G033082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G033082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G033082P06AtanDown_exact : rdn q11EdgeS002G033082P06AtanRatio = q11EdgeS002G033082P06AtanDown := by
  have hBridge1 : q11EdgeS002G033082P06AtanRatio = N3.frac (-3803313717426467) (36814462584549618) := rfl
  have hInt2 : 0 < (36814462584549618 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-113590892351 : Int) * 36814462584549618 ≤ (-3803313717426467 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11128465301424526 rfl
  have hInt4 : (-3803313717426467 : Int) * 1099511627776 < ((-113590892351 : Int)+1) * 36814462584549618 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25685997283125091 rfl
  have hBridge5 : (rdn q11EdgeS002G033082P06AtanRatio) = N3.frac (-113590892351) 1099511627776 := root129_rdn_cert (-113590892351 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G033082P06AtanDown = N3.frac (-113590892351) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-113590892351 : Int) * 1099511627776 = (-113590892351 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G033082P06AtanRatio) = q11EdgeS002G033082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G033082P06AtanUp_exact : rup q11EdgeS002G033082P06AtanRatio = q11EdgeS002G033082P06AtanUp := by
  have hBridge1 : q11EdgeS002G033082P06AtanRatio = N3.frac (-3803313717426467) (36814462584549618) := rfl
  have hInt2 : 0 < (36814462584549618 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-113590892350 : Int)-1) * 36814462584549618 < (-3803313717426467 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11128465301424525 rfl
  have hInt4 : (-3803313717426467 : Int) * 1099511627776 ≤ (-113590892350 : Int) * 36814462584549618 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25685997283125092 rfl
  have hBridge5 : (rup q11EdgeS002G033082P06AtanRatio) = N3.frac (-113590892350) 1099511627776 := root129_rup_cert (-113590892350 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G033082P06AtanUp = N3.frac (-56795446175) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-113590892350 : Int) * 549755813888 = (-56795446175 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G033082P06AtanRatio) = q11EdgeS002G033082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G033082P06AtanH0 : Rat := ((8915865863510520444913104679554476418817697562316493604912665135452567376008067665524392684550659318811006967028575786230853 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS002G033082P06AtanH1 : Rat := ((2451385855260953298667474476535932417147671383956599253561261145363084332252413056057242453279990587 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS002G033082P06AtanH2 : Rat := ((1215167317172167031366583707707800177044734956959636830683204048079361185093 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G033082P06AtanH3 : Rat := ((143498055509341140645554502786803707951504344431935 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G033082P06AtanH4 : Rat := ((13182057998335052689003127 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G033082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G033082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G033082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G033082P06AtanP1 : Rat := ((12902890825096470307201 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G033082P06AtanP2 : Rat := ((166484591644358672308346735181821455312454401 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G033082P06AtanP3 : Rat := ((2148132510047927995636712979152443463878631109278496194505774441601 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G033082P06AtanP4 : Rat := ((27717119254988861448314362764837080935103508383039237007977424381400322719574662704268801 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G033082P06AtanP5 : Rat := ((357630963733300494867907130749890116576873867659353092603677034830097754888185399832697508243787593646549936001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G033082P06AtanP6 : Rat := ((4614473280724811471135019692878384879757306607247295968536686585636879879892114603655192859046432147935682881290515318964803359443201 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G033082P06AtanH6_exact : hsum (-q11EdgeS002G033082P06AtanDown ^ 2) 6 0 = q11EdgeS002G033082P06AtanH6 := by
  have hBridge1 : q11EdgeS002G033082P06AtanDown = N3.frac (-113590892351) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-113590892351 : Int) * (-113590892351 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12902890825096470307201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G033082P06AtanDown * q11EdgeS002G033082P06AtanDown) = N3.frac (12902890825096470307201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P06AtanDown ^ 2) = (q11EdgeS002G033082P06AtanDown * q11EdgeS002G033082P06AtanDown) := pow_two q11EdgeS002G033082P06AtanDown
  have hBridge8 : (q11EdgeS002G033082P06AtanDown ^ 2) = N3.frac (12902890825096470307201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G033082P06AtanDown ^ 2)) = N3.frac (-12902890825096470307201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12902890825096470307201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G033082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G033082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G033082P06AtanH5_exact : hsum (-q11EdgeS002G033082P06AtanDown ^ 2) 5 1 = q11EdgeS002G033082P06AtanH5 := by
  have hBridge1 : q11EdgeS002G033082P06AtanDown = N3.frac (-113590892351) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-113590892351 : Int) * (-113590892351 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12902890825096470307201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G033082P06AtanDown * q11EdgeS002G033082P06AtanDown) = N3.frac (12902890825096470307201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P06AtanDown ^ 2) = (q11EdgeS002G033082P06AtanDown * q11EdgeS002G033082P06AtanDown) := pow_two q11EdgeS002G033082P06AtanDown
  have hBridge8 : (q11EdgeS002G033082P06AtanDown ^ 2) = N3.frac (12902890825096470307201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G033082P06AtanDown ^ 2)) = N3.frac (-12902890825096470307201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12902890825096470307201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G033082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G033082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-12902890825096470307201 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G033082P06AtanDown ^ 2)) * q11EdgeS002G033082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G033082P06AtanDown ^ 2)) * q11EdgeS002G033082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G033082P06AtanDown ^ 2)) * q11EdgeS002G033082P06AtanH6)) = q11EdgeS002G033082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G033082P06AtanDown ^ 2) 5 0 q11EdgeS002G033082P06AtanH6 q11EdgeS002G033082P06AtanH5 q11EdgeS002G033082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_4ab3a87da27427c8 : q11EdgeS002G033082P06AtanH4 = N3.frac (13182057998335052689003127) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G033082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082P06AtanH4_exact : hsum (-q11EdgeS002G033082P06AtanDown ^ 2) 4 2 = q11EdgeS002G033082P06AtanH4 := by
  have hBridge1 : q11EdgeS002G033082P06AtanDown = N3.frac (-113590892351) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-113590892351 : Int) * (-113590892351 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12902890825096470307201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G033082P06AtanDown * q11EdgeS002G033082P06AtanDown) = N3.frac (12902890825096470307201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P06AtanDown ^ 2) = (q11EdgeS002G033082P06AtanDown * q11EdgeS002G033082P06AtanDown) := pow_two q11EdgeS002G033082P06AtanDown
  have hBridge8 : (q11EdgeS002G033082P06AtanDown ^ 2) = N3.frac (12902890825096470307201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G033082P06AtanDown ^ 2)) = N3.frac (-12902890825096470307201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12902890825096470307201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G033082P06AtanH4 = N3.frac (13182057998335052689003127) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4ab3a87da27427c8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G033082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-12902890825096470307201 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-12902890825096470307201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G033082P06AtanDown ^ 2)) * q11EdgeS002G033082P06AtanH5) = N3.frac (-12902890825096470307201) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-12902890825096470307201 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13182057998335052689003127 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G033082P06AtanDown ^ 2)) * q11EdgeS002G033082P06AtanH5)) = N3.frac (13182057998335052689003127) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13182057998335052689003127 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13182057998335052689003127 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G033082P06AtanDown ^ 2)) * q11EdgeS002G033082P06AtanH5)) = q11EdgeS002G033082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G033082P06AtanDown ^ 2) 4 1 q11EdgeS002G033082P06AtanH5 q11EdgeS002G033082P06AtanH4 q11EdgeS002G033082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_14d4937e3e509e1a : q11EdgeS002G033082P06AtanH3 = N3.frac (143498055509341140645554502786803707951504344431935) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G033082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082P06AtanH3_exact : hsum (-q11EdgeS002G033082P06AtanDown ^ 2) 3 3 = q11EdgeS002G033082P06AtanH3 := by
  have hBridge1 : q11EdgeS002G033082P06AtanDown = N3.frac (-113590892351) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-113590892351 : Int) * (-113590892351 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12902890825096470307201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G033082P06AtanDown * q11EdgeS002G033082P06AtanDown) = N3.frac (12902890825096470307201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P06AtanDown ^ 2) = (q11EdgeS002G033082P06AtanDown * q11EdgeS002G033082P06AtanDown) := pow_two q11EdgeS002G033082P06AtanDown
  have hBridge8 : (q11EdgeS002G033082P06AtanDown ^ 2) = N3.frac (12902890825096470307201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G033082P06AtanDown ^ 2)) = N3.frac (-12902890825096470307201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12902890825096470307201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G033082P06AtanH3 = N3.frac (143498055509341140645554502786803707951504344431935) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_14d4937e3e509e1a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G033082P06AtanH4 = N3.frac (13182057998335052689003127) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4ab3a87da27427c8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-12902890825096470307201 : Int) * (13182057998335052689003127 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-170086655202606893801470807444044427776139617527 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G033082P06AtanDown ^ 2)) * q11EdgeS002G033082P06AtanH4) = N3.frac (-170086655202606893801470807444044427776139617527) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-170086655202606893801470807444044427776139617527 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143498055509341140645554502786803707951504344431935 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G033082P06AtanDown ^ 2)) * q11EdgeS002G033082P06AtanH4)) = N3.frac (143498055509341140645554502786803707951504344431935) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143498055509341140645554502786803707951504344431935 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143498055509341140645554502786803707951504344431935 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G033082P06AtanDown ^ 2)) * q11EdgeS002G033082P06AtanH4)) = q11EdgeS002G033082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G033082P06AtanDown ^ 2) 3 2 q11EdgeS002G033082P06AtanH4 q11EdgeS002G033082P06AtanH3 q11EdgeS002G033082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_475a2bcf1451cbd2 : q11EdgeS002G033082P06AtanH2 = N3.frac (1215167317172167031366583707707800177044734956959636830683204048079361185093) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G033082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082P06AtanH2_exact : hsum (-q11EdgeS002G033082P06AtanDown ^ 2) 2 4 = q11EdgeS002G033082P06AtanH2 := by
  have hBridge1 : q11EdgeS002G033082P06AtanDown = N3.frac (-113590892351) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-113590892351 : Int) * (-113590892351 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12902890825096470307201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G033082P06AtanDown * q11EdgeS002G033082P06AtanDown) = N3.frac (12902890825096470307201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P06AtanDown ^ 2) = (q11EdgeS002G033082P06AtanDown * q11EdgeS002G033082P06AtanDown) := pow_two q11EdgeS002G033082P06AtanDown
  have hBridge8 : (q11EdgeS002G033082P06AtanDown ^ 2) = N3.frac (12902890825096470307201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G033082P06AtanDown ^ 2)) = N3.frac (-12902890825096470307201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12902890825096470307201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G033082P06AtanH2 = N3.frac (1215167317172167031366583707707800177044734956959636830683204048079361185093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_475a2bcf1451cbd2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G033082P06AtanH3 = N3.frac (143498055509341140645554502786803707951504344431935) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_14d4937e3e509e1a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-12902890825096470307201 : Int) * (143498055509341140645554502786803707951504344431935 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1851539743850661806928292061408470884742276715033421459013809883284863935 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G033082P06AtanDown ^ 2)) * q11EdgeS002G033082P06AtanH3) = N3.frac (-1851539743850661806928292061408470884742276715033421459013809883284863935) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1851539743850661806928292061408470884742276715033421459013809883284863935 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1215167317172167031366583707707800177044734956959636830683204048079361185093 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G033082P06AtanDown ^ 2)) * q11EdgeS002G033082P06AtanH3)) = N3.frac (1215167317172167031366583707707800177044734956959636830683204048079361185093) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1215167317172167031366583707707800177044734956959636830683204048079361185093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1215167317172167031366583707707800177044734956959636830683204048079361185093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G033082P06AtanDown ^ 2)) * q11EdgeS002G033082P06AtanH3)) = q11EdgeS002G033082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G033082P06AtanDown ^ 2) 2 3 q11EdgeS002G033082P06AtanH3 q11EdgeS002G033082P06AtanH2 q11EdgeS002G033082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_12a3297cd71e5900 : q11EdgeS002G033082P06AtanH1 = N3.frac (2451385855260953298667474476535932417147671383956599253561261145363084332252413056057242453279990587) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G033082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082P06AtanH1_exact : hsum (-q11EdgeS002G033082P06AtanDown ^ 2) 1 5 = q11EdgeS002G033082P06AtanH1 := by
  have hBridge1 : q11EdgeS002G033082P06AtanDown = N3.frac (-113590892351) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-113590892351 : Int) * (-113590892351 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12902890825096470307201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G033082P06AtanDown * q11EdgeS002G033082P06AtanDown) = N3.frac (12902890825096470307201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P06AtanDown ^ 2) = (q11EdgeS002G033082P06AtanDown * q11EdgeS002G033082P06AtanDown) := pow_two q11EdgeS002G033082P06AtanDown
  have hBridge8 : (q11EdgeS002G033082P06AtanDown ^ 2) = N3.frac (12902890825096470307201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G033082P06AtanDown ^ 2)) = N3.frac (-12902890825096470307201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12902890825096470307201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G033082P06AtanH1 = N3.frac (2451385855260953298667474476535932417147671383956599253561261145363084332252413056057242453279990587) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_12a3297cd71e5900
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G033082P06AtanH2 = N3.frac (1215167317172167031366583707707800177044734956959636830683204048079361185093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_475a2bcf1451cbd2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-12902890825096470307201 : Int) * (1215167317172167031366583707707800177044734956959636830683204048079361185093 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-15679171227697846498775594089900275218452339365334695727571911671579451024226779219278757131754693 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G033082P06AtanDown ^ 2)) * q11EdgeS002G033082P06AtanH2) = N3.frac (-15679171227697846498775594089900275218452339365334695727571911671579451024226779219278757131754693) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-15679171227697846498775594089900275218452339365334695727571911671579451024226779219278757131754693 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2451385855260953298667474476535932417147671383956599253561261145363084332252413056057242453279990587 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G033082P06AtanDown ^ 2)) * q11EdgeS002G033082P06AtanH2)) = N3.frac (2451385855260953298667474476535932417147671383956599253561261145363084332252413056057242453279990587) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2451385855260953298667474476535932417147671383956599253561261145363084332252413056057242453279990587 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2451385855260953298667474476535932417147671383956599253561261145363084332252413056057242453279990587 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G033082P06AtanDown ^ 2)) * q11EdgeS002G033082P06AtanH2)) = q11EdgeS002G033082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G033082P06AtanDown ^ 2) 1 4 q11EdgeS002G033082P06AtanH2 q11EdgeS002G033082P06AtanH1 q11EdgeS002G033082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d9686020b7c125fb : q11EdgeS002G033082P06AtanH0 = N3.frac (8915865863510520444913104679554476418817697562316493604912665135452567376008067665524392684550659318811006967028575786230853) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G033082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082P06AtanH0_exact : hsum (-q11EdgeS002G033082P06AtanDown ^ 2) 0 6 = q11EdgeS002G033082P06AtanH0 := by
  have hBridge1 : q11EdgeS002G033082P06AtanDown = N3.frac (-113590892351) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-113590892351 : Int) * (-113590892351 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12902890825096470307201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G033082P06AtanDown * q11EdgeS002G033082P06AtanDown) = N3.frac (12902890825096470307201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P06AtanDown ^ 2) = (q11EdgeS002G033082P06AtanDown * q11EdgeS002G033082P06AtanDown) := pow_two q11EdgeS002G033082P06AtanDown
  have hBridge8 : (q11EdgeS002G033082P06AtanDown ^ 2) = N3.frac (12902890825096470307201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G033082P06AtanDown ^ 2)) = N3.frac (-12902890825096470307201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12902890825096470307201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G033082P06AtanH0 = N3.frac (8915865863510520444913104679554476418817697562316493604912665135452567376008067665524392684550659318811006967028575786230853) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d9686020b7c125fb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G033082P06AtanH1 = N3.frac (2451385855260953298667474476535932417147671383956599253561261145363084332252413056057242453279990587) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_12a3297cd71e5900
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-12902890825096470307201 : Int) * (2451385855260953298667474476535932417147671383956599253561261145363084332252413056057242453279990587 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-31629964060617818244655251435959725734733009836765867045569534960776634280287073867328464565018267114397523856994278316987 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G033082P06AtanDown ^ 2)) * q11EdgeS002G033082P06AtanH1) = N3.frac (-31629964060617818244655251435959725734733009836765867045569534960776634280287073867328464565018267114397523856994278316987) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-31629964060617818244655251435959725734733009836765867045569534960776634280287073867328464565018267114397523856994278316987 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8915865863510520444913104679554476418817697562316493604912665135452567376008067665524392684550659318811006967028575786230853 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G033082P06AtanDown ^ 2)) * q11EdgeS002G033082P06AtanH1)) = N3.frac (8915865863510520444913104679554476418817697562316493604912665135452567376008067665524392684550659318811006967028575786230853) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8915865863510520444913104679554476418817697562316493604912665135452567376008067665524392684550659318811006967028575786230853 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8915865863510520444913104679554476418817697562316493604912665135452567376008067665524392684550659318811006967028575786230853 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G033082P06AtanDown ^ 2)) * q11EdgeS002G033082P06AtanH1)) = q11EdgeS002G033082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G033082P06AtanDown ^ 2) 0 5 q11EdgeS002G033082P06AtanH1 q11EdgeS002G033082P06AtanH0 q11EdgeS002G033082P06AtanH1_exact hBridge33
theorem q11EdgeS002G033082P06AtanP0_exact : (q11EdgeS002G033082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G033082P06AtanP0 := by
  have hBridge1 : q11EdgeS002G033082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G033082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e0a55d97ce763faf : q11EdgeS002G033082P06AtanP1 = N3.frac (12902890825096470307201) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G033082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082P06AtanP1_exact : (q11EdgeS002G033082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G033082P06AtanP1 := by
  have hBridge1 : q11EdgeS002G033082P06AtanP1 = N3.frac (12902890825096470307201) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e0a55d97ce763faf
  have hBridge2 : q11EdgeS002G033082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G033082P06AtanDown = N3.frac (-113590892351) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-113590892351 : Int) * (-113590892351 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12902890825096470307201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G033082P06AtanDown * q11EdgeS002G033082P06AtanDown) = N3.frac (12902890825096470307201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082P06AtanDown ^ 2) = (q11EdgeS002G033082P06AtanDown * q11EdgeS002G033082P06AtanDown) := pow_two q11EdgeS002G033082P06AtanDown
  have hBridge10 : (q11EdgeS002G033082P06AtanDown ^ 2) = N3.frac (12902890825096470307201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (12902890825096470307201 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12902890825096470307201 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G033082P06AtanP0 * (q11EdgeS002G033082P06AtanDown ^ 2)) = N3.frac (12902890825096470307201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12902890825096470307201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (12902890825096470307201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G033082P06AtanP0 * (q11EdgeS002G033082P06AtanDown ^ 2)) = q11EdgeS002G033082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082P06AtanDown ^ 2) 0 q11EdgeS002G033082P06AtanP0 q11EdgeS002G033082P06AtanP1 q11EdgeS002G033082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9440cb4ac2efcf42 : q11EdgeS002G033082P06AtanP2 = N3.frac (166484591644358672308346735181821455312454401) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G033082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082P06AtanP2_exact : (q11EdgeS002G033082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G033082P06AtanP2 := by
  have hBridge1 : q11EdgeS002G033082P06AtanP2 = N3.frac (166484591644358672308346735181821455312454401) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9440cb4ac2efcf42
  have hBridge2 : q11EdgeS002G033082P06AtanP1 = N3.frac (12902890825096470307201) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e0a55d97ce763faf
  have hBridge3 : q11EdgeS002G033082P06AtanDown = N3.frac (-113590892351) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-113590892351 : Int) * (-113590892351 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12902890825096470307201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G033082P06AtanDown * q11EdgeS002G033082P06AtanDown) = N3.frac (12902890825096470307201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082P06AtanDown ^ 2) = (q11EdgeS002G033082P06AtanDown * q11EdgeS002G033082P06AtanDown) := pow_two q11EdgeS002G033082P06AtanDown
  have hBridge10 : (q11EdgeS002G033082P06AtanDown ^ 2) = N3.frac (12902890825096470307201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12902890825096470307201 : Int) * (12902890825096470307201 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (166484591644358672308346735181821455312454401 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G033082P06AtanP1 * (q11EdgeS002G033082P06AtanDown ^ 2)) = N3.frac (166484591644358672308346735181821455312454401) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (166484591644358672308346735181821455312454401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (166484591644358672308346735181821455312454401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G033082P06AtanP1 * (q11EdgeS002G033082P06AtanDown ^ 2)) = q11EdgeS002G033082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082P06AtanDown ^ 2) 1 q11EdgeS002G033082P06AtanP1 q11EdgeS002G033082P06AtanP2 q11EdgeS002G033082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_1c64086fa901f3ba : q11EdgeS002G033082P06AtanP3 = N3.frac (2148132510047927995636712979152443463878631109278496194505774441601) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G033082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082P06AtanP3_exact : (q11EdgeS002G033082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G033082P06AtanP3 := by
  have hBridge1 : q11EdgeS002G033082P06AtanP3 = N3.frac (2148132510047927995636712979152443463878631109278496194505774441601) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1c64086fa901f3ba
  have hBridge2 : q11EdgeS002G033082P06AtanP2 = N3.frac (166484591644358672308346735181821455312454401) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9440cb4ac2efcf42
  have hBridge3 : q11EdgeS002G033082P06AtanDown = N3.frac (-113590892351) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-113590892351 : Int) * (-113590892351 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12902890825096470307201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G033082P06AtanDown * q11EdgeS002G033082P06AtanDown) = N3.frac (12902890825096470307201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082P06AtanDown ^ 2) = (q11EdgeS002G033082P06AtanDown * q11EdgeS002G033082P06AtanDown) := pow_two q11EdgeS002G033082P06AtanDown
  have hBridge10 : (q11EdgeS002G033082P06AtanDown ^ 2) = N3.frac (12902890825096470307201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (166484591644358672308346735181821455312454401 : Int) * (12902890825096470307201 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2148132510047927995636712979152443463878631109278496194505774441601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G033082P06AtanP2 * (q11EdgeS002G033082P06AtanDown ^ 2)) = N3.frac (2148132510047927995636712979152443463878631109278496194505774441601) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2148132510047927995636712979152443463878631109278496194505774441601 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2148132510047927995636712979152443463878631109278496194505774441601 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G033082P06AtanP2 * (q11EdgeS002G033082P06AtanDown ^ 2)) = q11EdgeS002G033082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082P06AtanDown ^ 2) 2 q11EdgeS002G033082P06AtanP2 q11EdgeS002G033082P06AtanP3 q11EdgeS002G033082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_117861e75f3c6efe : q11EdgeS002G033082P06AtanP4 = N3.frac (27717119254988861448314362764837080935103508383039237007977424381400322719574662704268801) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G033082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082P06AtanP4_exact : (q11EdgeS002G033082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G033082P06AtanP4 := by
  have hBridge1 : q11EdgeS002G033082P06AtanP4 = N3.frac (27717119254988861448314362764837080935103508383039237007977424381400322719574662704268801) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_117861e75f3c6efe
  have hBridge2 : q11EdgeS002G033082P06AtanP3 = N3.frac (2148132510047927995636712979152443463878631109278496194505774441601) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1c64086fa901f3ba
  have hBridge3 : q11EdgeS002G033082P06AtanDown = N3.frac (-113590892351) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-113590892351 : Int) * (-113590892351 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12902890825096470307201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G033082P06AtanDown * q11EdgeS002G033082P06AtanDown) = N3.frac (12902890825096470307201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082P06AtanDown ^ 2) = (q11EdgeS002G033082P06AtanDown * q11EdgeS002G033082P06AtanDown) := pow_two q11EdgeS002G033082P06AtanDown
  have hBridge10 : (q11EdgeS002G033082P06AtanDown ^ 2) = N3.frac (12902890825096470307201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2148132510047927995636712979152443463878631109278496194505774441601 : Int) * (12902890825096470307201 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (27717119254988861448314362764837080935103508383039237007977424381400322719574662704268801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G033082P06AtanP3 * (q11EdgeS002G033082P06AtanDown ^ 2)) = N3.frac (27717119254988861448314362764837080935103508383039237007977424381400322719574662704268801) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (27717119254988861448314362764837080935103508383039237007977424381400322719574662704268801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (27717119254988861448314362764837080935103508383039237007977424381400322719574662704268801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G033082P06AtanP3 * (q11EdgeS002G033082P06AtanDown ^ 2)) = q11EdgeS002G033082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082P06AtanDown ^ 2) 3 q11EdgeS002G033082P06AtanP3 q11EdgeS002G033082P06AtanP4 q11EdgeS002G033082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e9e402346d73e7a7 : q11EdgeS002G033082P06AtanP5 = N3.frac (357630963733300494867907130749890116576873867659353092603677034830097754888185399832697508243787593646549936001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G033082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082P06AtanP5_exact : (q11EdgeS002G033082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G033082P06AtanP5 := by
  have hBridge1 : q11EdgeS002G033082P06AtanP5 = N3.frac (357630963733300494867907130749890116576873867659353092603677034830097754888185399832697508243787593646549936001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e9e402346d73e7a7
  have hBridge2 : q11EdgeS002G033082P06AtanP4 = N3.frac (27717119254988861448314362764837080935103508383039237007977424381400322719574662704268801) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_117861e75f3c6efe
  have hBridge3 : q11EdgeS002G033082P06AtanDown = N3.frac (-113590892351) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-113590892351 : Int) * (-113590892351 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12902890825096470307201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G033082P06AtanDown * q11EdgeS002G033082P06AtanDown) = N3.frac (12902890825096470307201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082P06AtanDown ^ 2) = (q11EdgeS002G033082P06AtanDown * q11EdgeS002G033082P06AtanDown) := pow_two q11EdgeS002G033082P06AtanDown
  have hBridge10 : (q11EdgeS002G033082P06AtanDown ^ 2) = N3.frac (12902890825096470307201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (27717119254988861448314362764837080935103508383039237007977424381400322719574662704268801 : Int) * (12902890825096470307201 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (357630963733300494867907130749890116576873867659353092603677034830097754888185399832697508243787593646549936001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G033082P06AtanP4 * (q11EdgeS002G033082P06AtanDown ^ 2)) = N3.frac (357630963733300494867907130749890116576873867659353092603677034830097754888185399832697508243787593646549936001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (357630963733300494867907130749890116576873867659353092603677034830097754888185399832697508243787593646549936001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (357630963733300494867907130749890116576873867659353092603677034830097754888185399832697508243787593646549936001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G033082P06AtanP4 * (q11EdgeS002G033082P06AtanDown ^ 2)) = q11EdgeS002G033082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082P06AtanDown ^ 2) 4 q11EdgeS002G033082P06AtanP4 q11EdgeS002G033082P06AtanP5 q11EdgeS002G033082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_9392597ed6f1aefd : q11EdgeS002G033082P06AtanP6 = N3.frac (4614473280724811471135019692878384879757306607247295968536686585636879879892114603655192859046432147935682881290515318964803359443201) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G033082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082P06AtanP6_exact : (q11EdgeS002G033082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G033082P06AtanP6 := by
  have hBridge1 : q11EdgeS002G033082P06AtanP6 = N3.frac (4614473280724811471135019692878384879757306607247295968536686585636879879892114603655192859046432147935682881290515318964803359443201) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_9392597ed6f1aefd
  have hBridge2 : q11EdgeS002G033082P06AtanP5 = N3.frac (357630963733300494867907130749890116576873867659353092603677034830097754888185399832697508243787593646549936001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e9e402346d73e7a7
  have hBridge3 : q11EdgeS002G033082P06AtanDown = N3.frac (-113590892351) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-113590892351 : Int) * (-113590892351 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12902890825096470307201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G033082P06AtanDown * q11EdgeS002G033082P06AtanDown) = N3.frac (12902890825096470307201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082P06AtanDown ^ 2) = (q11EdgeS002G033082P06AtanDown * q11EdgeS002G033082P06AtanDown) := pow_two q11EdgeS002G033082P06AtanDown
  have hBridge10 : (q11EdgeS002G033082P06AtanDown ^ 2) = N3.frac (12902890825096470307201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (357630963733300494867907130749890116576873867659353092603677034830097754888185399832697508243787593646549936001 : Int) * (12902890825096470307201 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (4614473280724811471135019692878384879757306607247295968536686585636879879892114603655192859046432147935682881290515318964803359443201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G033082P06AtanP5 * (q11EdgeS002G033082P06AtanDown ^ 2)) = N3.frac (4614473280724811471135019692878384879757306607247295968536686585636879879892114603655192859046432147935682881290515318964803359443201) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4614473280724811471135019692878384879757306607247295968536686585636879879892114603655192859046432147935682881290515318964803359443201 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (4614473280724811471135019692878384879757306607247295968536686585636879879892114603655192859046432147935682881290515318964803359443201 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G033082P06AtanP5 * (q11EdgeS002G033082P06AtanDown ^ 2)) = q11EdgeS002G033082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082P06AtanDown ^ 2) 5 q11EdgeS002G033082P06AtanP5 q11EdgeS002G033082P06AtanP6 q11EdgeS002G033082P06AtanP5_exact hBridge19
def q11EdgeS002G033082P06AtanSeries : QI := ⟨((-15916590492975573682618768064158715439687381613994418869456502480587123999616872367306662416811678467164421019583727566745529965087825929627817576374309011780279 : Rat) / (45045 * 2 ^ 520)), ((-15916590492831322075555610665505039189468908742823369246143920221671383917121370396694604537467257043092729599511789522756156616807252313031722492640344471833929 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G033082P06AtanShifted : QI := ⟨((2094283090621830182752687196420363947657652124238116282032660759169718031697746175881536403891394236613589014948325276393292757491560747405272838279837510650577615900434534649 : Rat) / (4295825958251953125 * 2 ^ 520)), ((2094283090635587088057823134039979460966161244479822270037772832306113989135421230158104880762938964028631140563019229375081932584944810348385902443370890793446363335467691783 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS002G033082P06AtanPositive : QI := ⟨((21067089887824909841915145493825418995963271569452104287850009494366503165049280422450501066936948387458045685434833865035147282874787285058717869535244053350038556396678320377 : Rat) / (4295825958251953125 * 2 ^ 520)), ((21067089887838666747294006371411375364539152754640609877760920887984904049208092906565014717238017397535446261703937994396367303311434319701136029359332137257950895594343198471 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS002G033082P06AtanValue : QI := ⟨((1570941278869 : Rat) / 1099511627776), ((1570941278871 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_f61e6fd5d8a82184 : q11EdgeS002G033082P06AtanSeries.lo = N3.frac (-15916590492975573682618768064158715439687381613994418869456502480587123999616872367306662416811678467164421019583727566745529965087825929627817576374309011780279) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G033082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3afc550f6b425a3b : q11EdgeS002G033082P06AtanSeries.hi = N3.frac (-15916590492831322075555610665505039189468908742823369246143920221671383917121370396694604537467257043092729599511789522756156616807252313031722492640344471833929) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G033082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082P06AtanSeries_exact : atser q11EdgeS002G033082P06AtanRatio = q11EdgeS002G033082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G033082P06AtanRatio q11EdgeS002G033082P06AtanDown q11EdgeS002G033082P06AtanUp q11EdgeS002G033082P06AtanH0 q11EdgeS002G033082P06AtanP6 q11EdgeS002G033082P06AtanSeries
    q11EdgeS002G033082P06AtanDown_exact q11EdgeS002G033082P06AtanUp_exact q11EdgeS002G033082P06AtanH0_exact q11EdgeS002G033082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G033082P06AtanDown = N3.frac (-113590892351) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G033082P06AtanUp = N3.frac (-56795446175) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G033082P06AtanH0 = N3.frac (8915865863510520444913104679554476418817697562316493604912665135452567376008067665524392684550659318811006967028575786230853) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d9686020b7c125fb
  have hBridge7 : q11EdgeS002G033082P06AtanP6 = N3.frac (4614473280724811471135019692878384879757306607247295968536686585636879879892114603655192859046432147935682881290515318964803359443201) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_9392597ed6f1aefd
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-113590892351 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 113590892350 rfl
  have hBridge11 : q11EdgeS002G033082P06AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-113590892351 : Int) * (8915865863510520444913104679554476418817697562316493604912665135452567376008067665524392684550659318811006967028575786230853 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-1012761159517979186814109099204466881530089074494767939267414470157703414474706954302105163395445843489136081705653958474594011157905403 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G033082P06AtanDown * q11EdgeS002G033082P06AtanH0) = N3.frac (-1012761159517979186814109099204466881530089074494767939267414470157703414474706954302105163395445843489136081705653958474594011157905403) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G033082P06AtanDown) = N3.frac (113590892351) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-113590892351) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (113590892351 : Int) * (4614473280724811471135019692878384879757306607247295968536686585636879879892114603655192859046432147935682881290515318964803359443201 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (524162137687377863072467965720013698211258293829528632797887048943304565212342999437552043174087190626787861040344437553847407160395804089855551 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G033082P06AtanDown) * q11EdgeS002G033082P06AtanP6) = N3.frac (524162137687377863072467965720013698211258293829528632797887048943304565212342999437552043174087190626787861040344437553847407160395804089855551) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (524162137687377863072467965720013698211258293829528632797887048943304565212342999437552043174087190626787861040344437553847407160395804089855551 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (524162137687377863072467965720013698211258293829528632797887048943304565212342999437552043174087190626787861040344437553847407160395804089855551 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G033082P06AtanDown) * q11EdgeS002G033082P06AtanP6) / (13 : Rat)) = N3.frac (524162137687377863072467965720013698211258293829528632797887048943304565212342999437552043174087190626787861040344437553847407160395804089855551) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-1012761159517979186814109099204466881530089074494767939267414470157703414474706954302105163395445843489136081705653958474594011157905403 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (524162137687377863072467965720013698211258293829528632797887048943304565212342999437552043174087190626787861040344437553847407160395804089855551 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-15916590492975573682618768064158715439687381613994418869456502480587123999616872367306662416811678467164421019583727566745529965087825929627817576374309011780279 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G033082P06AtanDown * q11EdgeS002G033082P06AtanH0) - (((-q11EdgeS002G033082P06AtanDown) * q11EdgeS002G033082P06AtanP6) / (13 : Rat))) = N3.frac (-15916590492975573682618768064158715439687381613994418869456502480587123999616872367306662416811678467164421019583727566745529965087825929627817576374309011780279) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-1012761159517979186814109099204466881530089074494767939267414470157703414474706954302105163395445843489136081705653958474594011157905403 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (524162137687377863072467965720013698211258293829528632797887048943304565212342999437552043174087190626787861040344437553847407160395804089855551 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-15916590492971941239004594535567623236684941919065814849480263847161834642367695266669740879825576231505224595352683926868520378135577767096196033451966312811849 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G033082P06AtanDown * q11EdgeS002G033082P06AtanH0) + (((-q11EdgeS002G033082P06AtanDown) * q11EdgeS002G033082P06AtanP6) / (13 : Rat))) = N3.frac (-15916590492971941239004594535567623236684941919065814849480263847161834642367695266669740879825576231505224595352683926868520378135577767096196033451966312811849) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-56795446175 : Int) * 1099511627776 - (-113590892351 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS002G033082P06AtanUp - q11EdgeS002G033082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-15916590492971941239004594535567623236684941919065814849480263847161834642367695266669740879825576231505224595352683926868520378135577767096196033451966312811849 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-15916590492831322075555610665505039189468908742823369246143920221671383917121370396694604537467257043092729599511789522756156616807252313031722492640344471833929 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G033082P06AtanDown * q11EdgeS002G033082P06AtanH0) + (((-q11EdgeS002G033082P06AtanDown) * q11EdgeS002G033082P06AtanP6) / (13 : Rat))) + (q11EdgeS002G033082P06AtanUp - q11EdgeS002G033082P06AtanDown)) = N3.frac (-15916590492831322075555610665505039189468908742823369246143920221671383917121370396694604537467257043092729599511789522756156616807252313031722492640344471833929) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G033082P06AtanSeries.lo = N3.frac (-15916590492975573682618768064158715439687381613994418869456502480587123999616872367306662416811678467164421019583727566745529965087825929627817576374309011780279) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f61e6fd5d8a82184
  have hBridge53 : q11EdgeS002G033082P06AtanSeries.hi = N3.frac (-15916590492831322075555610665505039189468908742823369246143920221671383917121370396694604537467257043092729599511789522756156616807252313031722492640344471833929) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3afc550f6b425a3b
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-15916590492975573682618768064158715439687381613994418869456502480587123999616872367306662416811678467164421019583727566745529965087825929627817576374309011780279 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-15916590492975573682618768064158715439687381613994418869456502480587123999616872367306662416811678467164421019583727566745529965087825929627817576374309011780279 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G033082P06AtanDown * q11EdgeS002G033082P06AtanH0) - (((-q11EdgeS002G033082P06AtanDown) * q11EdgeS002G033082P06AtanP6) / (13 : Rat))) = q11EdgeS002G033082P06AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-15916590492831322075555610665505039189468908742823369246143920221671383917121370396694604537467257043092729599511789522756156616807252313031722492640344471833929 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-15916590492831322075555610665505039189468908742823369246143920221671383917121370396694604537467257043092729599511789522756156616807252313031722492640344471833929 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G033082P06AtanDown * q11EdgeS002G033082P06AtanH0) + (((-q11EdgeS002G033082P06AtanDown) * q11EdgeS002G033082P06AtanP6) / (13 : Rat))) + (q11EdgeS002G033082P06AtanUp - q11EdgeS002G033082P06AtanDown)) = q11EdgeS002G033082P06AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_62bb763bbb241f7a : q11EdgeS002G033082P06AtanShifted.lo = N3.frac (2094283090621830182752687196420363947657652124238116282032660759169718031697746175881536403891394236613589014948325276393292757491560747405272838279837510650577615900434534649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G033082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0a00db7afaea02fd : q11EdgeS002G033082P06AtanShifted.hi = N3.frac (2094283090635587088057823134039979460966161244479822270037772832306113989135421230158104880762938964028631140563019229375081932584944810348385902443370890793446363335467691783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G033082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082P06AtanShifted_exact : atanS q11EdgeS002G033082P06AtanReduced = q11EdgeS002G033082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G033082P06AtanReduced q11EdgeS002G033082P06AtanRatio q11EdgeS002G033082P06AtanIndex q11EdgeS002G033082P06AtanSeries q11EdgeS002G033082P06AtanShifted
    q11EdgeS002G033082P06AtanIndex_exact q11EdgeS002G033082P06AtanRatio_exact q11EdgeS002G033082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G033082P06AtanSeries.lo = N3.frac (-15916590492975573682618768064158715439687381613994418869456502480587123999616872367306662416811678467164421019583727566745529965087825929627817576374309011780279) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f61e6fd5d8a82184
  have hBridge9 : q11EdgeS002G033082P06AtanSeries.hi = N3.frac (-15916590492831322075555610665505039189468908742823369246143920221671383917121370396694604537467257043092729599511789522756156616807252313031722492640344471833929) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3afc550f6b425a3b
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-15916590492975573682618768064158715439687381613994418869456502480587123999616872367306662416811678467164421019583727566745529965087825929627817576374309011780279 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2094283090621830182752687196420363947657652124238116282032660759169718031697746175881536403891394236613589014948325276393292757491560747405272838279837510650577615900434534649 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS002G033082P06AtanSeries.lo) = N3.frac (2094283090621830182752687196420363947657652124238116282032660759169718031697746175881536403891394236613589014948325276393292757491560747405272838279837510650577615900434534649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-15916590492831322075555610665505039189468908742823369246143920221671383917121370396694604537467257043092729599511789522756156616807252313031722492640344471833929 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2094283090635587088057823134039979460966161244479822270037772832306113989135421230158104880762938964028631140563019229375081932584944810348385902443370890793446363335467691783 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS002G033082P06AtanSeries.hi) = N3.frac (2094283090635587088057823134039979460966161244479822270037772832306113989135421230158104880762938964028631140563019229375081932584944810348385902443370890793446363335467691783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G033082P06AtanShifted.lo = N3.frac (2094283090621830182752687196420363947657652124238116282032660759169718031697746175881536403891394236613589014948325276393292757491560747405272838279837510650577615900434534649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_62bb763bbb241f7a
  have hBridge21 : q11EdgeS002G033082P06AtanShifted.hi = N3.frac (2094283090635587088057823134039979460966161244479822270037772832306113989135421230158104880762938964028631140563019229375081932584944810348385902443370890793446363335467691783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0a00db7afaea02fd
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (2094283090621830182752687196420363947657652124238116282032660759169718031697746175881536403891394236613589014948325276393292757491560747405272838279837510650577615900434534649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2094283090621830182752687196420363947657652124238116282032660759169718031697746175881536403891394236613589014948325276393292757491560747405272838279837510650577615900434534649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS002G033082P06AtanSeries.lo) = q11EdgeS002G033082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (2094283090635587088057823134039979460966161244479822270037772832306113989135421230158104880762938964028631140563019229375081932584944810348385902443370890793446363335467691783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2094283090635587088057823134039979460966161244479822270037772832306113989135421230158104880762938964028631140563019229375081932584944810348385902443370890793446363335467691783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS002G033082P06AtanSeries.hi) = q11EdgeS002G033082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G033082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_fbe2a08cb66aed06 : q11EdgeS002G033082P06AtanPositive.lo = N3.frac (21067089887824909841915145493825418995963271569452104287850009494366503165049280422450501066936948387458045685434833865035147282874787285058717869535244053350038556396678320377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G033082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_90cb4d669de24ad2 : q11EdgeS002G033082P06AtanPositive.hi = N3.frac (21067089887838666747294006371411375364539152754640609877760920887984904049208092906565014717238017397535446261703937994396367303311434319701136029359332137257950895594343198471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G033082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082P06AtanPositive_exact : atanP q11EdgeS002G033082P06AtanMagnitude = q11EdgeS002G033082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G033082P06AtanMagnitude q11EdgeS002G033082P06AtanReduced q11EdgeS002G033082P06AtanShifted q11EdgeS002G033082P06AtanPositive
    q11EdgeS002G033082P06AtanReduced_exact q11EdgeS002G033082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G033082P06AtanMagnitude = N3.frac (8885950826801467) (1270659277343750) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1270659277343750 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1270659277343749 rfl
  have hInt7 : (1 : Int) * 1270659277343750 < (8885950826801467 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7615291549457716 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G033082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G033082P06AtanShifted.lo = N3.frac (2094283090621830182752687196420363947657652124238116282032660759169718031697746175881536403891394236613589014948325276393292757491560747405272838279837510650577615900434534649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_62bb763bbb241f7a
  have hBridge24 : q11EdgeS002G033082P06AtanShifted.hi = N3.frac (2094283090635587088057823134039979460966161244479822270037772832306113989135421230158104880762938964028631140563019229375081932584944810348385902443370890793446363335467691783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0a00db7afaea02fd
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2094283090635587088057823134039979460966161244479822270037772832306113989135421230158104880762938964028631140563019229375081932584944810348385902443370890793446363335467691783 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (21067089887824909841915145493825418995963271569452104287850009494366503165049280422450501066936948387458045685434833865035147282874787285058717869535244053350038556396678320377 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G033082P06AtanShifted.hi) = N3.frac (21067089887824909841915145493825418995963271569452104287850009494366503165049280422450501066936948387458045685434833865035147282874787285058717869535244053350038556396678320377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2094283090621830182752687196420363947657652124238116282032660759169718031697746175881536403891394236613589014948325276393292757491560747405272838279837510650577615900434534649 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (21067089887838666747294006371411375364539152754640609877760920887984904049208092906565014717238017397535446261703937994396367303311434319701136029359332137257950895594343198471 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G033082P06AtanShifted.lo) = N3.frac (21067089887838666747294006371411375364539152754640609877760920887984904049208092906565014717238017397535446261703937994396367303311434319701136029359332137257950895594343198471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G033082P06AtanPositive.lo = N3.frac (21067089887824909841915145493825418995963271569452104287850009494366503165049280422450501066936948387458045685434833865035147282874787285058717869535244053350038556396678320377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fbe2a08cb66aed06
  have hBridge46 : q11EdgeS002G033082P06AtanPositive.hi = N3.frac (21067089887838666747294006371411375364539152754640609877760920887984904049208092906565014717238017397535446261703937994396367303311434319701136029359332137257950895594343198471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_90cb4d669de24ad2
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (21067089887824909841915145493825418995963271569452104287850009494366503165049280422450501066936948387458045685434833865035147282874787285058717869535244053350038556396678320377 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (21067089887824909841915145493825418995963271569452104287850009494366503165049280422450501066936948387458045685434833865035147282874787285058717869535244053350038556396678320377 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G033082P06AtanShifted.hi) = q11EdgeS002G033082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (21067089887838666747294006371411375364539152754640609877760920887984904049208092906565014717238017397535446261703937994396367303311434319701136029359332137257950895594343198471 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (21067089887838666747294006371411375364539152754640609877760920887984904049208092906565014717238017397535446261703937994396367303311434319701136029359332137257950895594343198471 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G033082P06AtanShifted.lo) = q11EdgeS002G033082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G033082P06AtanValue_exact : atanI q11EdgeS002G033082P06AtanArgument = q11EdgeS002G033082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G033082P06AtanArgument q11EdgeS002G033082P06AtanMagnitude q11EdgeS002G033082P06AtanPositive q11EdgeS002G033082P06AtanValue
    q11EdgeS002G033082P06AtanMagnitude_exact q11EdgeS002G033082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G033082P06AtanArgument = N3.frac (8885950826801467) (1270659277343750) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1270659277343750 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1270659277343749 rfl
  have hInt7 : (0 : Int) * 1270659277343750 ≤ (8885950826801467 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8885950826801467 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G033082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G033082P06AtanPositive.lo = N3.frac (21067089887824909841915145493825418995963271569452104287850009494366503165049280422450501066936948387458045685434833865035147282874787285058717869535244053350038556396678320377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fbe2a08cb66aed06
  have hBridge10 : q11EdgeS002G033082P06AtanPositive.hi = N3.frac (21067089887838666747294006371411375364539152754640609877760920887984904049208092906565014717238017397535446261703937994396367303311434319701136029359332137257950895594343198471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_90cb4d669de24ad2
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1570941278869 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (21067089887824909841915145493825418995963271569452104287850009494366503165049280422450501066936948387458045685434833865035147282874787285058717869535244053350038556396678320377 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 12925266746823127909719184105513459304224405110020205702898562835815258966993643148958368573904480521970626380984061325523166466452740247869067706574600208072957197164899991552 rfl
  have hInt13 : (21067089887824909841915145493825418995963271569452104287850009494366503165049280422450501066936948387458045685434833865035147282874787285058717869535244053350038556396678320377 : Int) * 1099511627776 < ((1570941278869 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1819721246445043143755228883846461076935458986380779641328923131773775718911213383513321556977554753915542687668533014337852665658200505139650645951743983927042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS002G033082P06AtanPositive.lo) = N3.frac (1570941278869) 1099511627776 := root129_rdn_cert (1570941278869 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1570941278871 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (21067089887838666747294006371411375364539152754640609877760920887984904049208092906565014717238017397535446261703937994396367303311434319701136029359332137257950895594343198471 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 13306156179826690351423531286734475823250423581440529579743691595799751184987832245586698186134100610527575603529766745239914677590452499905964306441823373213317128443444330495 rfl
  have hInt17 : (21067089887838666747294006371411375364539152754640609877760920887984904049208092906565014717238017397535446261703937994396367303311434319701136029359332137257950895594343198471 : Int) * 1099511627776 ≤ (1570941278871 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1438831813441480702050881702625444557909440514960455764483794371789283500917024286884991944747934665358593465122827594621104454520488253102754046084520818786682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS002G033082P06AtanPositive.hi) = N3.frac (1570941278871) 1099511627776 := root129_rup_cert (1570941278871 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G033082P06AtanValue.lo = N3.frac (1570941278869) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G033082P06AtanValue.hi = N3.frac (1570941278871) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1570941278869 : Int) * 1099511627776 = (1570941278869 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G033082P06AtanPositive.lo) = q11EdgeS002G033082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1570941278871 : Int) * 1099511627776 = (1570941278871 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G033082P06AtanPositive.hi) = q11EdgeS002G033082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G033082P06 : EV := ⟨⟨((-699068897357 : Rat) / 1099511627776), ((-349534448677 : Rat) / 549755813888)⟩, ⟨((23180283141 : Rat) / 68719476736), ((370884530257 : Rat) / 1099511627776)⟩, ⟨((1570941278869 : Rat) / 1099511627776), ((1570941278871 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G033082P06AtU_exact : edge q11EdgeS002G033082P06U q11EdgeS002G033082Y = q11EdgeS002G033082P06 := by
  refine q11Edge082_exact q11EdgeS002G033082P06U q11EdgeS002G033082Y q11EdgeS002G033082P06LogArgument q11EdgeS002G033082P06AtanArgument q11EdgeS002G033082P06LogValue q11EdgeS002G033082P06AtanValue q11EdgeS002G033082P06
    q11EdgeS002G033082P06LogArgument_exact q11EdgeS002G033082P06AtanArgument_exact q11EdgeS002G033082P06LogValue_exact q11EdgeS002G033082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G033082P06U = N3.frac (26657852480404401) (19218764272370000) := rfl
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
  have hInt18 : (0 : Int) * 19218764272370000 ≤ (26657852480404401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26657852480404401 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G033082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15375011417896 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15375011417895 rfl
  have hInt22 : (0 : Int) * 15375011417896 ≤ (3049582265625 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3049582265625 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G033082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G033082P06LogValue.lo = N3.frac (23180283141) (34359738368) := rfl
  have hBridge25 : q11EdgeS002G033082P06LogValue.hi = N3.frac (370884530257) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (23180283141 : Int) * (68719476736 : Int) = (23180283141 : Int) * 2 * 34359738368 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082P06LogValue.lo) = N3.frac (23180283141) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (370884530257 : Int) * (1099511627776 : Int) = (370884530257 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082P06LogValue.hi) = N3.frac (370884530257) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G033082P06AtanValue.lo = N3.frac (1570941278869) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G033082P06AtanValue.hi = N3.frac (1570941278871) (1099511627776) := rfl
  have hInt38 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((23180283141 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-45539193595 : Int) * 68719476736 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082P06LogValue.lo) - (1 : Rat)) = N3.frac (-45539193595) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (264140684861959636516864000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (26657852480404401 : Int) * (-45539193595 : Int) * (264140684861959636516864000 : Int) = (-242795420986417392205802319 : Int) * 19218764272370000 * 68719476736 := rfl
  have hBridge47 : (q11EdgeS002G033082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082P06LogValue.lo) - (1 : Rat))) = N3.frac (-242795420986417392205802319) (264140684861959636516864000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15375011417896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (16905003831165416737079296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (3049582265625 : Int) * (1570941278869 : Int) * (16905003831165416737079296 : Int) = (4790714664377159957578125 : Int) * 15375011417896 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G033082Y * q11EdgeS002G033082P06AtanValue.lo) = N3.frac (4790714664377159957578125) (16905003831165416737079296) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (264140684861959636516864000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (16905003831165416737079296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2113125478895677092134912000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-242795420986417392205802319 : Int) * 16905003831165416737079296 + (4790714664377159957578125 : Int) * 264140684861959636516864000) * (2113125478895677092134912000 : Int) = (-1343524034844194142949152927 : Int) * 264140684861959636516864000 * 16905003831165416737079296 := rfl
  have hBridge57 : ((q11EdgeS002G033082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS002G033082Y * q11EdgeS002G033082P06AtanValue.lo)) = N3.frac (-1343524034844194142949152927) (2113125478895677092134912000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((370884530257 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-728627097519 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082P06LogValue.hi) - (1 : Rat)) = N3.frac (-728627097519) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (21131254788956770921349120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (26657852480404401 : Int) * (-728627097519 : Int) * (21131254788956770921349120000 : Int) = (-19423633678886733523983781119 : Int) * 19218764272370000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G033082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082P06LogValue.hi) - (1 : Rat))) = N3.frac (-19423633678886733523983781119) (21131254788956770921349120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15375011417896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (16905003831165416737079296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (3049582265625 : Int) * (1570941278871 : Int) * (16905003831165416737079296 : Int) = (4790714664383259122109375 : Int) * 15375011417896 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G033082Y * q11EdgeS002G033082P06AtanValue.hi) = N3.frac (4790714664383259122109375) (16905003831165416737079296) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (21131254788956770921349120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (16905003831165416737079296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (21131254788956770921349120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-19423633678886733523983781119 : Int) * 16905003831165416737079296 + (4790714664383259122109375 : Int) * 21131254788956770921349120000) * (21131254788956770921349120000 : Int) = (-13435240348407659621347062369 : Int) * 21131254788956770921349120000 * 16905003831165416737079296 := rfl
  have hBridge77 : ((q11EdgeS002G033082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS002G033082Y * q11EdgeS002G033082P06AtanValue.hi)) = N3.frac (-13435240348407659621347062369) (21131254788956770921349120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2113125478895677092134912000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-699068897357 : Int) * 2113125478895677092134912000 ≤ (-1343524034844194142949152927 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 864314175688660958102683648 rfl
  have hInt80 : (-1343524034844194142949152927 : Int) * 1099511627776 < ((-699068897357 : Int)+1) * 2113125478895677092134912000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1248811303207016134032228351 rfl
  have hBridge81 : (rdn ((q11EdgeS002G033082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS002G033082Y * q11EdgeS002G033082P06AtanValue.lo))) = N3.frac (-699068897357) 1099511627776 := root129_rdn_cert (-699068897357 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (21131254788956770921349120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-699068897354 : Int)-1) * 21131254788956770921349120000 < (-13435240348407659621347062369 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4073878855000404224592838655 rfl
  have hInt84 : (-13435240348407659621347062369 : Int) * 1099511627776 ≤ (-699068897354 : Int) * 21131254788956770921349120000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17057375933956366696756281344 rfl
  have hBridge85 : (rup ((q11EdgeS002G033082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS002G033082Y * q11EdgeS002G033082P06AtanValue.hi))) = N3.frac (-699068897354) 1099511627776 := root129_rup_cert (-699068897354 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G033082P06.g.lo = N3.frac (-699068897357) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-699068897357 : Int) * 1099511627776 = (-699068897357 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G033082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS002G033082Y * q11EdgeS002G033082P06AtanValue.lo))) = q11EdgeS002G033082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G033082P06.g.hi = N3.frac (-349534448677) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-699068897354 : Int) * 549755813888 = (-349534448677 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G033082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS002G033082Y * q11EdgeS002G033082P06AtanValue.hi))) = q11EdgeS002G033082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G033082P06.l.lo = N3.frac (23180283141) (68719476736) := rfl
  have hInt97 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (23180283141 : Int) * 68719476736 = (23180283141 : Int) * 68719476736 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082P06LogValue.lo) = q11EdgeS002G033082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G033082P06.l.hi = N3.frac (370884530257) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (370884530257 : Int) * 1099511627776 = (370884530257 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082P06LogValue.hi) = q11EdgeS002G033082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G033082P06.a.lo = N3.frac (1570941278869) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1570941278869 : Int) * 1099511627776 = (1570941278869 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G033082P06AtanValue.lo = q11EdgeS002G033082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G033082P06.a.hi = N3.frac (1570941278871) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1570941278871 : Int) * 1099511627776 = (1570941278871 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G033082P06AtanValue.hi = q11EdgeS002G033082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G033082P06_exact : edge (q11EdgeS002G033082X - pinnedEdge 6) q11EdgeS002G033082Y = q11EdgeS002G033082P06 := by
  rw [q11EdgeS002G033082P06U_exact]
  exact q11EdgeS002G033082P06AtU_exact

end Li2Lean.P0.Q11Data
end
