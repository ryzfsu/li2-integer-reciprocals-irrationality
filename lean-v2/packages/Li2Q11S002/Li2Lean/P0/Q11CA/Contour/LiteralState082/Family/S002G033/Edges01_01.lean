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
def q11EdgeS002G033082P01U : Rat := ((38669580150635651 : Rat) / 19218764272370000)
def q11EdgeS002G033082P01LogArgument : Rat := ((1509867604018332405922760328756301 : Rat) / 369360900156925575545416900000000)
def q11EdgeS002G033082P01AtanArgument : Rat := ((5524225735805093 : Rat) / 544568261718750)
theorem q11EdgeS002G033082P01U_exact : q11EdgeS002G033082X - pinnedEdge 1 = q11EdgeS002G033082P01U := by
  have hBridge1 : q11EdgeS002G033082X = N3.frac (45876616752774401) (19218764272370000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((45876616752774401 : Int) * 32 - (12 : Int) * 19218764272370000) * (19218764272370000 : Int) = (38669580150635651 : Int) * 19218764272370000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G033082X - pinnedEdge 1) = N3.frac (38669580150635651) (19218764272370000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G033082P01U = N3.frac (38669580150635651) (19218764272370000) := rfl
  have hInt9 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (38669580150635651 : Int) * 19218764272370000 = (38669580150635651 : Int) * 19218764272370000 := rfl
  have hBridge12 : (q11EdgeS002G033082X - pinnedEdge 1) = q11EdgeS002G033082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G033082P01LogArgument_exact : q11EdgeS002G033082P01U ^ 2 + q11EdgeS002G033082Y ^ 2 = q11EdgeS002G033082P01LogArgument := by
  have hBridge1 : q11EdgeS002G033082P01U = N3.frac (38669580150635651) (19218764272370000) := rfl
  have hInt2 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (369360900156925575545416900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (38669580150635651 : Int) * (38669580150635651 : Int) * (369360900156925575545416900000000 : Int) = (1495336429026434737084259352193801 : Int) * 19218764272370000 * 19218764272370000 := rfl
  have hBridge6 : (q11EdgeS002G033082P01U * q11EdgeS002G033082P01U) = N3.frac (1495336429026434737084259352193801) (369360900156925575545416900000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P01U ^ 2) = (q11EdgeS002G033082P01U * q11EdgeS002G033082P01U) := pow_two q11EdgeS002G033082P01U
  have hBridge8 : (q11EdgeS002G033082P01U ^ 2) = N3.frac (1495336429026434737084259352193801) (369360900156925575545416900000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1495336429026434737084259352193801 : Int) * 236390976100432368349066816 + (9299951994814508056640625 : Int) * 369360900156925575545416900000000) * (369360900156925575545416900000000 : Int) = (1509867604018332405922760328756301 : Int) * 369360900156925575545416900000000 * 236390976100432368349066816 := rfl
  have hBridge21 : ((q11EdgeS002G033082P01U ^ 2) + (q11EdgeS002G033082Y ^ 2)) = N3.frac (1509867604018332405922760328756301) (369360900156925575545416900000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G033082P01LogArgument = N3.frac (1509867604018332405922760328756301) (369360900156925575545416900000000) := rfl
  have hInt23 : (369360900156925575545416900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (369360900156925575545416900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1509867604018332405922760328756301 : Int) * 369360900156925575545416900000000 = (1509867604018332405922760328756301 : Int) * 369360900156925575545416900000000 := rfl
  have hBridge26 : ((q11EdgeS002G033082P01U ^ 2) + (q11EdgeS002G033082Y ^ 2)) = q11EdgeS002G033082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G033082P01AtanArgument_exact : q11EdgeS002G033082P01U / q11EdgeS002G033082Y = q11EdgeS002G033082P01AtanArgument := by
  have hBridge1 : q11EdgeS002G033082P01U = N3.frac (38669580150635651) (19218764272370000) := rfl
  have hBridge2 : q11EdgeS002G033082Y = N3.frac (3049582265625) (15375011417896) := rfl
  have hInt3 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15375011417896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (544568261718750 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3049582265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (38669580150635651 : Int) * 15375011417896 * (544568261718750 : Int) = (5524225735805093 : Int) * 19218764272370000 * (3049582265625 : Int) := rfl
  have hBridge8 : (q11EdgeS002G033082P01U / q11EdgeS002G033082Y) = N3.frac (5524225735805093) (544568261718750) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G033082P01AtanArgument = N3.frac (5524225735805093) (544568261718750) := rfl
  have hInt10 : (544568261718750 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (544568261718750 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5524225735805093 : Int) * 544568261718750 = (5524225735805093 : Int) * 544568261718750 := rfl
  have hBridge13 : (q11EdgeS002G033082P01U / q11EdgeS002G033082Y) = q11EdgeS002G033082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G033082P01LogK : Int := 2
def q11EdgeS002G033082P01LogDown : Rat := ((561820764703 : Rat) / 549755813888)
def q11EdgeS002G033082P01LogUp : Rat := ((1123641529407 : Rat) / 1099511627776)
def q11EdgeS002G033082P01LogY : Rat := ((12064950815 : Rat) / 1111576578591)
theorem q11EdgeS002G033082P01LogK_exact : logRed q11EdgeS002G033082P01LogArgument = q11EdgeS002G033082P01LogK := by
  have hBridge1 : q11EdgeS002G033082P01LogArgument = N3.frac (1509867604018332405922760328756301) (369360900156925575545416900000000) := rfl
  have hInt2 : (369360900156925575545416900000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (177850581031003009174020313933701 : Int) * 1509867604018332405922760328756301 + (-727014772111670674074551929533767 : Int) * 369360900156925575545416900000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G033082P01LogArgument.num = (1509867604018332405922760328756301 : Int) ∧ q11EdgeS002G033082P01LogArgument.den = (369360900156925575545416900000000 : Nat) := N3.canonical hInt2 (177850581031003009174020313933701) (-727014772111670674074551929533767) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 110 ≤ 1509867604018332405922760328756301 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1509867604018332405922760328756301 : Nat) < 2 ^ (110 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1509867604018332405922760328756301 = 110 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 108 ≤ 369360900156925575545416900000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (369360900156925575545416900000000 : Nat) < 2 ^ (108 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 369360900156925575545416900000000 = 108 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (369360900156925575545416900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1477443600627702302181667600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1509867604018332405922760328756301 : Int) * 1 * (1477443600627702302181667600000000 : Int) = (1509867604018332405922760328756301 : Int) * 369360900156925575545416900000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G033082P01LogArgument / pow2z (2 : Int)) = N3.frac (1509867604018332405922760328756301) (1477443600627702302181667600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1477443600627702302181667600000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1477443600627702302181667599999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1509867604018332405922760328756301 : Int) * 3 ≤ (4 : Int) * 1477443600627702302181667600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1380171590455811990958389413731097 rfl
  have hBridge42 : (q11EdgeS002G033082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1477443600627702302181667600000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1477443600627702302181667599999999 rfl
  have hInt45 : (2 : Int) * 1477443600627702302181667600000000 ≤ (1509867604018332405922760328756301 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1574715610799592613404945786268903 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G033082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (110 : Int) - 108 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G033082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G033082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1509867604018332405922760328756301 : Int) - (Nat.log2 369360900156925575545416900000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G033082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G033082P01LogDown_exact : rdn (q11EdgeS002G033082P01LogArgument / pow2z q11EdgeS002G033082P01LogK) = q11EdgeS002G033082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G033082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G033082P01LogK]
  have hBridge8 : pow2z q11EdgeS002G033082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082P01LogArgument = N3.frac (1509867604018332405922760328756301) (369360900156925575545416900000000) := rfl
  have hInt10 : (369360900156925575545416900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1477443600627702302181667600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1509867604018332405922760328756301 : Int) * 1 * (1477443600627702302181667600000000 : Int) = (1509867604018332405922760328756301 : Int) * 369360900156925575545416900000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G033082P01LogArgument / pow2z q11EdgeS002G033082P01LogK) = N3.frac (1509867604018332405922760328756301) (1477443600627702302181667600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1477443600627702302181667600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1123641529406 : Int) * 1477443600627702302181667600000000 ≤ (1509867604018332405922760328756301 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26785746108439878439968526616576 rfl
  have hInt18 : (1509867604018332405922760328756301 : Int) * 1099511627776 < ((1123641529406 : Int)+1) * 1477443600627702302181667600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1450657854519262423741699073383423 rfl
  have hBridge19 : (rdn (q11EdgeS002G033082P01LogArgument / pow2z q11EdgeS002G033082P01LogK)) = N3.frac (1123641529406) 1099511627776 := root129_rdn_cert (1123641529406 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G033082P01LogDown = N3.frac (561820764703) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1123641529406 : Int) * 549755813888 = (561820764703 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G033082P01LogArgument / pow2z q11EdgeS002G033082P01LogK)) = q11EdgeS002G033082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G033082P01LogUp_exact : rup (q11EdgeS002G033082P01LogArgument / pow2z q11EdgeS002G033082P01LogK) = q11EdgeS002G033082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G033082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G033082P01LogK]
  have hBridge8 : pow2z q11EdgeS002G033082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082P01LogArgument = N3.frac (1509867604018332405922760328756301) (369360900156925575545416900000000) := rfl
  have hInt10 : (369360900156925575545416900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1477443600627702302181667600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1509867604018332405922760328756301 : Int) * 1 * (1477443600627702302181667600000000 : Int) = (1509867604018332405922760328756301 : Int) * 369360900156925575545416900000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G033082P01LogArgument / pow2z q11EdgeS002G033082P01LogK) = N3.frac (1509867604018332405922760328756301) (1477443600627702302181667600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1477443600627702302181667600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1123641529407 : Int)-1) * 1477443600627702302181667600000000 < (1509867604018332405922760328756301 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26785746108439878439968526616575 rfl
  have hInt18 : (1509867604018332405922760328756301 : Int) * 1099511627776 ≤ (1123641529407 : Int) * 1477443600627702302181667600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1450657854519262423741699073383424 rfl
  have hBridge19 : (rup (q11EdgeS002G033082P01LogArgument / pow2z q11EdgeS002G033082P01LogK)) = N3.frac (1123641529407) 1099511627776 := root129_rup_cert (1123641529407 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G033082P01LogUp = N3.frac (1123641529407) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1123641529407 : Int) * 1099511627776 = (1123641529407 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G033082P01LogArgument / pow2z q11EdgeS002G033082P01LogK)) = q11EdgeS002G033082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G033082P01LogY_exact : logCoordinate q11EdgeS002G033082P01LogDown = q11EdgeS002G033082P01LogY := by
  have hBridge1 : q11EdgeS002G033082P01LogDown = N3.frac (561820764703) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((561820764703 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (12064950815 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G033082P01LogDown - (1 : Rat)) = N3.frac (12064950815) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((561820764703 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1111576578591 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G033082P01LogDown + (1 : Rat)) = N3.frac (1111576578591) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1111576578591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1111576578591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12064950815 : Int) * 549755813888 * (1111576578591 : Int) = (12064950815 : Int) * 549755813888 * (1111576578591 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G033082P01LogDown - (1 : Rat)) / (q11EdgeS002G033082P01LogDown + (1 : Rat))) = N3.frac (12064950815) (1111576578591) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G033082P01LogDown = ((q11EdgeS002G033082P01LogDown - (1 : Rat)) / (q11EdgeS002G033082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G033082P01LogDown = N3.frac (12064950815) (1111576578591) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G033082P01LogY = N3.frac (12064950815) (1111576578591) := rfl
  have hInt23 : (1111576578591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1111576578591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12064950815 : Int) * 1111576578591 = (12064950815 : Int) * 1111576578591 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G033082P01LogDown = q11EdgeS002G033082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G033082P01LogH0 : Rat := ((73923138978799606226839074962932794318459176614761975964232473090337150523603890693172443781481959693998780716450106904884 : Rat) / 73920235991565574453578120379635507654608250308688856823689145572572606933215943440967888226167204535118398634991793846959)
def q11EdgeS002G033082P01LogH1 : Rat := ((19943161880655168540139931503468553735039234288178861509079523710873970160517887132319741534410693 : Rat) / 59825256573620010160870865563895782241943596581814137511461680888416196963645592766156214122301039)
def q11EdgeS002G033082P01LogH2 : Rat := ((48421957463814873616661073205756926833529694820460918596496710812131341344 : Rat) / 242089414088710516696330789854849355180301031001932496192621647274812623595)
def q11EdgeS002G033082P01LogH3 : Rat := ((5598462527358401397934080745202134879765118576957 : Rat) / 39185646845789257611952481158903700592295880469999)
def q11EdgeS002G033082P01LogH4 : Rat := ((503442128079123145091708 : Rat) / 4530542463597603198332697)
def q11EdgeS002G033082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G033082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G033082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G033082P01LogP1 : Rat := ((145563038168369164225 : Rat) / 1235602490072073599545281)
def q11EdgeS002G033082P01LogP2 : Rat := ((21188598080806098128572006561825019850625 : Rat) / 1526713513472308738128018746450793529569969368961)
def q11EdgeS002G033082P01LogP3 : Rat := ((3084276711170611682485817633086190051412975581693765593890625 : Rat) / 1886411018873068961270110050817007962443904137677396074228220628115423041)
def q11EdgeS002G033082P01LogP4 : Rat := ((448956688629939864919354616948153325027538444637074184516706137655175297312890625 : Rat) / 2330854152218961434839124632359575931504295970720031331615390164483747933648529588291800550219521)
def q11EdgeS002G033082P01LogP5 : Rat := ((65351499602984566932817418410780620362765525155208748762224921046734760646347261991156032850087890625 : Rat) / 2880009194476580822866680014790993804724996765273591824299577100230101568826595198998748891928592384485132414350329630401)
def q11EdgeS002G033082P01LogP6 : Rat := ((9512762831069404798860176173242399513874072703563454774033909581376664947990494873695510574254642518922661612324462890625 : Rat) / 3558546532125730140789751159000756368213706069852477204319076914590688670732512255096348574211005338308659477844529062742480289818701974393687681)
theorem q11EdgeS002G033082P01LogH6_exact : hsum (q11EdgeS002G033082P01LogY ^ 2) 6 0 = q11EdgeS002G033082P01LogH6 := by
  have hBridge1 : q11EdgeS002G033082P01LogY = N3.frac (12064950815) (1111576578591) := rfl
  have hInt2 : (1111576578591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1111576578591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1235602490072073599545281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12064950815 : Int) * (12064950815 : Int) * (1235602490072073599545281 : Int) = (145563038168369164225 : Int) * 1111576578591 * 1111576578591 := rfl
  have hBridge6 : (q11EdgeS002G033082P01LogY * q11EdgeS002G033082P01LogY) = N3.frac (145563038168369164225) (1235602490072073599545281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P01LogY ^ 2) = (q11EdgeS002G033082P01LogY * q11EdgeS002G033082P01LogY) := pow_two q11EdgeS002G033082P01LogY
  have hBridge8 : (q11EdgeS002G033082P01LogY ^ 2) = N3.frac (145563038168369164225) (1235602490072073599545281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G033082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G033082P01LogH5_exact : hsum (q11EdgeS002G033082P01LogY ^ 2) 5 1 = q11EdgeS002G033082P01LogH5 := by
  have hBridge1 : q11EdgeS002G033082P01LogY = N3.frac (12064950815) (1111576578591) := rfl
  have hInt2 : (1111576578591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1111576578591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1235602490072073599545281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12064950815 : Int) * (12064950815 : Int) * (1235602490072073599545281 : Int) = (145563038168369164225 : Int) * 1111576578591 * 1111576578591 := rfl
  have hBridge6 : (q11EdgeS002G033082P01LogY * q11EdgeS002G033082P01LogY) = N3.frac (145563038168369164225) (1235602490072073599545281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P01LogY ^ 2) = (q11EdgeS002G033082P01LogY * q11EdgeS002G033082P01LogY) := pow_two q11EdgeS002G033082P01LogY
  have hBridge8 : (q11EdgeS002G033082P01LogY ^ 2) = N3.frac (145563038168369164225) (1235602490072073599545281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G033082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1235602490072073599545281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (145563038168369164225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1235602490072073599545281 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G033082P01LogY ^ 2) * q11EdgeS002G033082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G033082P01LogY ^ 2) * q11EdgeS002G033082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G033082P01LogY ^ 2) * q11EdgeS002G033082P01LogH6)) = q11EdgeS002G033082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G033082P01LogY ^ 2) 5 0 q11EdgeS002G033082P01LogH6 q11EdgeS002G033082P01LogH5 q11EdgeS002G033082P01LogH6_exact hBridge32
theorem q11EdgeS002G033082P01LogH4_exact : hsum (q11EdgeS002G033082P01LogY ^ 2) 4 2 = q11EdgeS002G033082P01LogH4 := by
  have hBridge1 : q11EdgeS002G033082P01LogY = N3.frac (12064950815) (1111576578591) := rfl
  have hInt2 : (1111576578591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1111576578591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1235602490072073599545281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12064950815 : Int) * (12064950815 : Int) * (1235602490072073599545281 : Int) = (145563038168369164225 : Int) * 1111576578591 * 1111576578591 := rfl
  have hBridge6 : (q11EdgeS002G033082P01LogY * q11EdgeS002G033082P01LogY) = N3.frac (145563038168369164225) (1235602490072073599545281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P01LogY ^ 2) = (q11EdgeS002G033082P01LogY * q11EdgeS002G033082P01LogY) := pow_two q11EdgeS002G033082P01LogY
  have hBridge8 : (q11EdgeS002G033082P01LogY ^ 2) = N3.frac (145563038168369164225) (1235602490072073599545281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082P01LogH4 = N3.frac (503442128079123145091708) (4530542463597603198332697) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G033082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1235602490072073599545281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13591627390792809594998091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (145563038168369164225 : Int) * (1 : Int) * (13591627390792809594998091 : Int) = (145563038168369164225 : Int) * 1235602490072073599545281 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G033082P01LogY ^ 2) * q11EdgeS002G033082P01LogH5) = N3.frac (145563038168369164225) (13591627390792809594998091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13591627390792809594998091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4530542463597603198332697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13591627390792809594998091 + (145563038168369164225 : Int) * 9) * (4530542463597603198332697 : Int) = (503442128079123145091708 : Int) * 9 * 13591627390792809594998091 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G033082P01LogY ^ 2) * q11EdgeS002G033082P01LogH5)) = N3.frac (503442128079123145091708) (4530542463597603198332697) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4530542463597603198332697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4530542463597603198332697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (503442128079123145091708 : Int) * 4530542463597603198332697 = (503442128079123145091708 : Int) * 4530542463597603198332697 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G033082P01LogY ^ 2) * q11EdgeS002G033082P01LogH5)) = q11EdgeS002G033082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G033082P01LogY ^ 2) 4 1 q11EdgeS002G033082P01LogH5 q11EdgeS002G033082P01LogH4 q11EdgeS002G033082P01LogH5_exact hBridge32
theorem q11EdgeS002G033082P01LogH3_exact : hsum (q11EdgeS002G033082P01LogY ^ 2) 3 3 = q11EdgeS002G033082P01LogH3 := by
  have hBridge1 : q11EdgeS002G033082P01LogY = N3.frac (12064950815) (1111576578591) := rfl
  have hInt2 : (1111576578591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1111576578591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1235602490072073599545281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12064950815 : Int) * (12064950815 : Int) * (1235602490072073599545281 : Int) = (145563038168369164225 : Int) * 1111576578591 * 1111576578591 := rfl
  have hBridge6 : (q11EdgeS002G033082P01LogY * q11EdgeS002G033082P01LogY) = N3.frac (145563038168369164225) (1235602490072073599545281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P01LogY ^ 2) = (q11EdgeS002G033082P01LogY * q11EdgeS002G033082P01LogY) := pow_two q11EdgeS002G033082P01LogY
  have hBridge8 : (q11EdgeS002G033082P01LogY ^ 2) = N3.frac (145563038168369164225) (1235602490072073599545281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082P01LogH3 = N3.frac (5598462527358401397934080745202134879765118576957) (39185646845789257611952481158903700592295880469999) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G033082P01LogH4 = N3.frac (503442128079123145091708) (4530542463597603198332697) := rfl
  have hInt19 : (1235602490072073599545281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4530542463597603198332697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5597949549398465373136068736986242941756554352857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (145563038168369164225 : Int) * (503442128079123145091708 : Int) * (5597949549398465373136068736986242941756554352857 : Int) = (73282565705146399716001173698848286937746300 : Int) * 1235602490072073599545281 * 4530542463597603198332697 := rfl
  have hBridge23 : ((q11EdgeS002G033082P01LogY ^ 2) * q11EdgeS002G033082P01LogH4) = N3.frac (73282565705146399716001173698848286937746300) (5597949549398465373136068736986242941756554352857) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5597949549398465373136068736986242941756554352857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (39185646845789257611952481158903700592295880469999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5597949549398465373136068736986242941756554352857 + (73282565705146399716001173698848286937746300 : Int) * 7) * (39185646845789257611952481158903700592295880469999 : Int) = (5598462527358401397934080745202134879765118576957 : Int) * 7 * 5597949549398465373136068736986242941756554352857 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G033082P01LogY ^ 2) * q11EdgeS002G033082P01LogH4)) = N3.frac (5598462527358401397934080745202134879765118576957) (39185646845789257611952481158903700592295880469999) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (39185646845789257611952481158903700592295880469999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (39185646845789257611952481158903700592295880469999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5598462527358401397934080745202134879765118576957 : Int) * 39185646845789257611952481158903700592295880469999 = (5598462527358401397934080745202134879765118576957 : Int) * 39185646845789257611952481158903700592295880469999 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G033082P01LogY ^ 2) * q11EdgeS002G033082P01LogH4)) = q11EdgeS002G033082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G033082P01LogY ^ 2) 3 2 q11EdgeS002G033082P01LogH4 q11EdgeS002G033082P01LogH3 q11EdgeS002G033082P01LogH4_exact hBridge32
theorem q11EdgeS002G033082P01LogH2_exact : hsum (q11EdgeS002G033082P01LogY ^ 2) 2 4 = q11EdgeS002G033082P01LogH2 := by
  have hBridge1 : q11EdgeS002G033082P01LogY = N3.frac (12064950815) (1111576578591) := rfl
  have hInt2 : (1111576578591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1111576578591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1235602490072073599545281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12064950815 : Int) * (12064950815 : Int) * (1235602490072073599545281 : Int) = (145563038168369164225 : Int) * 1111576578591 * 1111576578591 := rfl
  have hBridge6 : (q11EdgeS002G033082P01LogY * q11EdgeS002G033082P01LogY) = N3.frac (145563038168369164225) (1235602490072073599545281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P01LogY ^ 2) = (q11EdgeS002G033082P01LogY * q11EdgeS002G033082P01LogY) := pow_two q11EdgeS002G033082P01LogY
  have hBridge8 : (q11EdgeS002G033082P01LogY ^ 2) = N3.frac (145563038168369164225) (1235602490072073599545281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082P01LogH2 = N3.frac (48421957463814873616661073205756926833529694820460918596496710812131341344) (242089414088710516696330789854849355180301031001932496192621647274812623595) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G033082P01LogH3 = N3.frac (5598462527358401397934080745202134879765118576957) (39185646845789257611952481158903700592295880469999) := rfl
  have hInt19 : (1235602490072073599545281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (39185646845789257611952481158903700592295880469999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (48417882817742103339266157970969871036060206200386499238524329454962524719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (145563038168369164225 : Int) * (5598462527358401397934080745202134879765118576957 : Int) * (48417882817742103339266157970969871036060206200386499238524329454962524719 : Int) = (814929214554055478983046957411159493897724014883871594476271433763325 : Int) * 1235602490072073599545281 * 39185646845789257611952481158903700592295880469999 := rfl
  have hBridge23 : ((q11EdgeS002G033082P01LogY ^ 2) * q11EdgeS002G033082P01LogH3) = N3.frac (814929214554055478983046957411159493897724014883871594476271433763325) (48417882817742103339266157970969871036060206200386499238524329454962524719) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48417882817742103339266157970969871036060206200386499238524329454962524719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (242089414088710516696330789854849355180301031001932496192621647274812623595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 48417882817742103339266157970969871036060206200386499238524329454962524719 + (814929214554055478983046957411159493897724014883871594476271433763325 : Int) * 5) * (242089414088710516696330789854849355180301031001932496192621647274812623595 : Int) = (48421957463814873616661073205756926833529694820460918596496710812131341344 : Int) * 5 * 48417882817742103339266157970969871036060206200386499238524329454962524719 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G033082P01LogY ^ 2) * q11EdgeS002G033082P01LogH3)) = N3.frac (48421957463814873616661073205756926833529694820460918596496710812131341344) (242089414088710516696330789854849355180301031001932496192621647274812623595) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (242089414088710516696330789854849355180301031001932496192621647274812623595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (242089414088710516696330789854849355180301031001932496192621647274812623595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (48421957463814873616661073205756926833529694820460918596496710812131341344 : Int) * 242089414088710516696330789854849355180301031001932496192621647274812623595 = (48421957463814873616661073205756926833529694820460918596496710812131341344 : Int) * 242089414088710516696330789854849355180301031001932496192621647274812623595 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G033082P01LogY ^ 2) * q11EdgeS002G033082P01LogH3)) = q11EdgeS002G033082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G033082P01LogY ^ 2) 2 3 q11EdgeS002G033082P01LogH3 q11EdgeS002G033082P01LogH2 q11EdgeS002G033082P01LogH3_exact hBridge32
theorem q11EdgeS002G033082P01LogH1_exact : hsum (q11EdgeS002G033082P01LogY ^ 2) 1 5 = q11EdgeS002G033082P01LogH1 := by
  have hBridge1 : q11EdgeS002G033082P01LogY = N3.frac (12064950815) (1111576578591) := rfl
  have hInt2 : (1111576578591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1111576578591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1235602490072073599545281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12064950815 : Int) * (12064950815 : Int) * (1235602490072073599545281 : Int) = (145563038168369164225 : Int) * 1111576578591 * 1111576578591 := rfl
  have hBridge6 : (q11EdgeS002G033082P01LogY * q11EdgeS002G033082P01LogY) = N3.frac (145563038168369164225) (1235602490072073599545281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P01LogY ^ 2) = (q11EdgeS002G033082P01LogY * q11EdgeS002G033082P01LogY) := pow_two q11EdgeS002G033082P01LogY
  have hBridge8 : (q11EdgeS002G033082P01LogY ^ 2) = N3.frac (145563038168369164225) (1235602490072073599545281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082P01LogH1 = N3.frac (19943161880655168540139931503468553735039234288178861509079523710873970160517887132319741534410693) (59825256573620010160870865563895782241943596581814137511461680888416196963645592766156214122301039) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G033082P01LogH2 = N3.frac (48421957463814873616661073205756926833529694820460918596496710812131341344) (242089414088710516696330789854849355180301031001932496192621647274812623595) := rfl
  have hInt19 : (1235602490072073599545281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (242089414088710516696330789854849355180301031001932496192621647274812623595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (59825256573620010160870865563895782241943596581814137511461680888416196963645592766156214122301039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (145563038168369164225 : Int) * (48421957463814873616661073205756926833529694820460918596496710812131341344 : Int) * (59825256573620010160870865563895782241943596581814137511461680888416196963645592766156214122301039 : Int) = (1409689448498486516309648836626321058035427574149005258963414735237839302689543601003493643680 : Int) * 1235602490072073599545281 * 242089414088710516696330789854849355180301031001932496192621647274812623595 := rfl
  have hBridge23 : ((q11EdgeS002G033082P01LogY ^ 2) * q11EdgeS002G033082P01LogH2) = N3.frac (1409689448498486516309648836626321058035427574149005258963414735237839302689543601003493643680) (59825256573620010160870865563895782241943596581814137511461680888416196963645592766156214122301039) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (59825256573620010160870865563895782241943596581814137511461680888416196963645592766156214122301039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (59825256573620010160870865563895782241943596581814137511461680888416196963645592766156214122301039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 59825256573620010160870865563895782241943596581814137511461680888416196963645592766156214122301039 + (1409689448498486516309648836626321058035427574149005258963414735237839302689543601003493643680 : Int) * 3) * (59825256573620010160870865563895782241943596581814137511461680888416196963645592766156214122301039 : Int) = (19943161880655168540139931503468553735039234288178861509079523710873970160517887132319741534410693 : Int) * 3 * 59825256573620010160870865563895782241943596581814137511461680888416196963645592766156214122301039 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G033082P01LogY ^ 2) * q11EdgeS002G033082P01LogH2)) = N3.frac (19943161880655168540139931503468553735039234288178861509079523710873970160517887132319741534410693) (59825256573620010160870865563895782241943596581814137511461680888416196963645592766156214122301039) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (59825256573620010160870865563895782241943596581814137511461680888416196963645592766156214122301039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (59825256573620010160870865563895782241943596581814137511461680888416196963645592766156214122301039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19943161880655168540139931503468553735039234288178861509079523710873970160517887132319741534410693 : Int) * 59825256573620010160870865563895782241943596581814137511461680888416196963645592766156214122301039 = (19943161880655168540139931503468553735039234288178861509079523710873970160517887132319741534410693 : Int) * 59825256573620010160870865563895782241943596581814137511461680888416196963645592766156214122301039 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G033082P01LogY ^ 2) * q11EdgeS002G033082P01LogH2)) = q11EdgeS002G033082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G033082P01LogY ^ 2) 1 4 q11EdgeS002G033082P01LogH2 q11EdgeS002G033082P01LogH1 q11EdgeS002G033082P01LogH2_exact hBridge32
theorem q11EdgeS002G033082P01LogH0_exact : hsum (q11EdgeS002G033082P01LogY ^ 2) 0 6 = q11EdgeS002G033082P01LogH0 := by
  have hBridge1 : q11EdgeS002G033082P01LogY = N3.frac (12064950815) (1111576578591) := rfl
  have hInt2 : (1111576578591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1111576578591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1235602490072073599545281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12064950815 : Int) * (12064950815 : Int) * (1235602490072073599545281 : Int) = (145563038168369164225 : Int) * 1111576578591 * 1111576578591 := rfl
  have hBridge6 : (q11EdgeS002G033082P01LogY * q11EdgeS002G033082P01LogY) = N3.frac (145563038168369164225) (1235602490072073599545281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P01LogY ^ 2) = (q11EdgeS002G033082P01LogY * q11EdgeS002G033082P01LogY) := pow_two q11EdgeS002G033082P01LogY
  have hBridge8 : (q11EdgeS002G033082P01LogY ^ 2) = N3.frac (145563038168369164225) (1235602490072073599545281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082P01LogH0 = N3.frac (73923138978799606226839074962932794318459176614761975964232473090337150523603890693172443781481959693998780716450106904884) (73920235991565574453578120379635507654608250308688856823689145572572606933215943440967888226167204535118398634991793846959) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G033082P01LogH1 = N3.frac (19943161880655168540139931503468553735039234288178861509079523710873970160517887132319741534410693) (59825256573620010160870865563895782241943596581814137511461680888416196963645592766156214122301039) := rfl
  have hInt19 : (1235602490072073599545281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (59825256573620010160870865563895782241943596581814137511461680888416196963645592766156214122301039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (73920235991565574453578120379635507654608250308688856823689145572572606933215943440967888226167204535118398634991793846959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (145563038168369164225 : Int) * (19943161880655168540139931503468553735039234288178861509079523710873970160517887132319741534410693 : Int) * (73920235991565574453578120379635507654608250308688856823689145572572606933215943440967888226167204535118398634991793846959 : Int) = (2902987234031773260954583297286663850926306073119140543327517764543590387947252204555555314755158880382081458313057925 : Int) * 1235602490072073599545281 * 59825256573620010160870865563895782241943596581814137511461680888416196963645592766156214122301039 := rfl
  have hBridge23 : ((q11EdgeS002G033082P01LogY ^ 2) * q11EdgeS002G033082P01LogH1) = N3.frac (2902987234031773260954583297286663850926306073119140543327517764543590387947252204555555314755158880382081458313057925) (73920235991565574453578120379635507654608250308688856823689145572572606933215943440967888226167204535118398634991793846959) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (73920235991565574453578120379635507654608250308688856823689145572572606933215943440967888226167204535118398634991793846959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (73920235991565574453578120379635507654608250308688856823689145572572606933215943440967888226167204535118398634991793846959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 73920235991565574453578120379635507654608250308688856823689145572572606933215943440967888226167204535118398634991793846959 + (2902987234031773260954583297286663850926306073119140543327517764543590387947252204555555314755158880382081458313057925 : Int) * 1) * (73920235991565574453578120379635507654608250308688856823689145572572606933215943440967888226167204535118398634991793846959 : Int) = (73923138978799606226839074962932794318459176614761975964232473090337150523603890693172443781481959693998780716450106904884 : Int) * 1 * 73920235991565574453578120379635507654608250308688856823689145572572606933215943440967888226167204535118398634991793846959 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G033082P01LogY ^ 2) * q11EdgeS002G033082P01LogH1)) = N3.frac (73923138978799606226839074962932794318459176614761975964232473090337150523603890693172443781481959693998780716450106904884) (73920235991565574453578120379635507654608250308688856823689145572572606933215943440967888226167204535118398634991793846959) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (73920235991565574453578120379635507654608250308688856823689145572572606933215943440967888226167204535118398634991793846959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (73920235991565574453578120379635507654608250308688856823689145572572606933215943440967888226167204535118398634991793846959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (73923138978799606226839074962932794318459176614761975964232473090337150523603890693172443781481959693998780716450106904884 : Int) * 73920235991565574453578120379635507654608250308688856823689145572572606933215943440967888226167204535118398634991793846959 = (73923138978799606226839074962932794318459176614761975964232473090337150523603890693172443781481959693998780716450106904884 : Int) * 73920235991565574453578120379635507654608250308688856823689145572572606933215943440967888226167204535118398634991793846959 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G033082P01LogY ^ 2) * q11EdgeS002G033082P01LogH1)) = q11EdgeS002G033082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G033082P01LogY ^ 2) 0 5 q11EdgeS002G033082P01LogH1 q11EdgeS002G033082P01LogH0 q11EdgeS002G033082P01LogH1_exact hBridge32
theorem q11EdgeS002G033082P01LogP0_exact : (q11EdgeS002G033082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G033082P01LogP0 := by
  have hBridge1 : q11EdgeS002G033082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G033082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G033082P01LogP1_exact : (q11EdgeS002G033082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G033082P01LogP1 := by
  have hBridge1 : q11EdgeS002G033082P01LogP1 = N3.frac (145563038168369164225) (1235602490072073599545281) := rfl
  have hBridge2 : q11EdgeS002G033082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G033082P01LogY = N3.frac (12064950815) (1111576578591) := rfl
  have hInt4 : (1111576578591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1111576578591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1235602490072073599545281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12064950815 : Int) * (12064950815 : Int) * (1235602490072073599545281 : Int) = (145563038168369164225 : Int) * 1111576578591 * 1111576578591 := rfl
  have hBridge8 : (q11EdgeS002G033082P01LogY * q11EdgeS002G033082P01LogY) = N3.frac (145563038168369164225) (1235602490072073599545281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082P01LogY ^ 2) = (q11EdgeS002G033082P01LogY * q11EdgeS002G033082P01LogY) := pow_two q11EdgeS002G033082P01LogY
  have hBridge10 : (q11EdgeS002G033082P01LogY ^ 2) = N3.frac (145563038168369164225) (1235602490072073599545281) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1235602490072073599545281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1235602490072073599545281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (145563038168369164225 : Int) * (1235602490072073599545281 : Int) = (145563038168369164225 : Int) * 1 * 1235602490072073599545281 := rfl
  have hBridge15 : (q11EdgeS002G033082P01LogP0 * (q11EdgeS002G033082P01LogY ^ 2)) = N3.frac (145563038168369164225) (1235602490072073599545281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1235602490072073599545281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1235602490072073599545281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (145563038168369164225 : Int) * 1235602490072073599545281 = (145563038168369164225 : Int) * 1235602490072073599545281 := rfl
  have hBridge19 : (q11EdgeS002G033082P01LogP0 * (q11EdgeS002G033082P01LogY ^ 2)) = q11EdgeS002G033082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082P01LogY ^ 2) 0 q11EdgeS002G033082P01LogP0 q11EdgeS002G033082P01LogP1 q11EdgeS002G033082P01LogP0_exact hBridge19
theorem q11EdgeS002G033082P01LogP2_exact : (q11EdgeS002G033082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G033082P01LogP2 := by
  have hBridge1 : q11EdgeS002G033082P01LogP2 = N3.frac (21188598080806098128572006561825019850625) (1526713513472308738128018746450793529569969368961) := rfl
  have hBridge2 : q11EdgeS002G033082P01LogP1 = N3.frac (145563038168369164225) (1235602490072073599545281) := rfl
  have hBridge3 : q11EdgeS002G033082P01LogY = N3.frac (12064950815) (1111576578591) := rfl
  have hInt4 : (1111576578591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1111576578591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1235602490072073599545281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12064950815 : Int) * (12064950815 : Int) * (1235602490072073599545281 : Int) = (145563038168369164225 : Int) * 1111576578591 * 1111576578591 := rfl
  have hBridge8 : (q11EdgeS002G033082P01LogY * q11EdgeS002G033082P01LogY) = N3.frac (145563038168369164225) (1235602490072073599545281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082P01LogY ^ 2) = (q11EdgeS002G033082P01LogY * q11EdgeS002G033082P01LogY) := pow_two q11EdgeS002G033082P01LogY
  have hBridge10 : (q11EdgeS002G033082P01LogY ^ 2) = N3.frac (145563038168369164225) (1235602490072073599545281) := hBridge9.trans hBridge8
  have hInt11 : (1235602490072073599545281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1235602490072073599545281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1526713513472308738128018746450793529569969368961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (145563038168369164225 : Int) * (145563038168369164225 : Int) * (1526713513472308738128018746450793529569969368961 : Int) = (21188598080806098128572006561825019850625 : Int) * 1235602490072073599545281 * 1235602490072073599545281 := rfl
  have hBridge15 : (q11EdgeS002G033082P01LogP1 * (q11EdgeS002G033082P01LogY ^ 2)) = N3.frac (21188598080806098128572006561825019850625) (1526713513472308738128018746450793529569969368961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1526713513472308738128018746450793529569969368961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1526713513472308738128018746450793529569969368961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (21188598080806098128572006561825019850625 : Int) * 1526713513472308738128018746450793529569969368961 = (21188598080806098128572006561825019850625 : Int) * 1526713513472308738128018746450793529569969368961 := rfl
  have hBridge19 : (q11EdgeS002G033082P01LogP1 * (q11EdgeS002G033082P01LogY ^ 2)) = q11EdgeS002G033082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082P01LogY ^ 2) 1 q11EdgeS002G033082P01LogP1 q11EdgeS002G033082P01LogP2 q11EdgeS002G033082P01LogP1_exact hBridge19
theorem q11EdgeS002G033082P01LogP3_exact : (q11EdgeS002G033082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G033082P01LogP3 := by
  have hBridge1 : q11EdgeS002G033082P01LogP3 = N3.frac (3084276711170611682485817633086190051412975581693765593890625) (1886411018873068961270110050817007962443904137677396074228220628115423041) := rfl
  have hBridge2 : q11EdgeS002G033082P01LogP2 = N3.frac (21188598080806098128572006561825019850625) (1526713513472308738128018746450793529569969368961) := rfl
  have hBridge3 : q11EdgeS002G033082P01LogY = N3.frac (12064950815) (1111576578591) := rfl
  have hInt4 : (1111576578591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1111576578591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1235602490072073599545281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12064950815 : Int) * (12064950815 : Int) * (1235602490072073599545281 : Int) = (145563038168369164225 : Int) * 1111576578591 * 1111576578591 := rfl
  have hBridge8 : (q11EdgeS002G033082P01LogY * q11EdgeS002G033082P01LogY) = N3.frac (145563038168369164225) (1235602490072073599545281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082P01LogY ^ 2) = (q11EdgeS002G033082P01LogY * q11EdgeS002G033082P01LogY) := pow_two q11EdgeS002G033082P01LogY
  have hBridge10 : (q11EdgeS002G033082P01LogY ^ 2) = N3.frac (145563038168369164225) (1235602490072073599545281) := hBridge9.trans hBridge8
  have hInt11 : (1526713513472308738128018746450793529569969368961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1235602490072073599545281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1886411018873068961270110050817007962443904137677396074228220628115423041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (21188598080806098128572006561825019850625 : Int) * (145563038168369164225 : Int) * (1886411018873068961270110050817007962443904137677396074228220628115423041 : Int) = (3084276711170611682485817633086190051412975581693765593890625 : Int) * 1526713513472308738128018746450793529569969368961 * 1235602490072073599545281 := rfl
  have hBridge15 : (q11EdgeS002G033082P01LogP2 * (q11EdgeS002G033082P01LogY ^ 2)) = N3.frac (3084276711170611682485817633086190051412975581693765593890625) (1886411018873068961270110050817007962443904137677396074228220628115423041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1886411018873068961270110050817007962443904137677396074228220628115423041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1886411018873068961270110050817007962443904137677396074228220628115423041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3084276711170611682485817633086190051412975581693765593890625 : Int) * 1886411018873068961270110050817007962443904137677396074228220628115423041 = (3084276711170611682485817633086190051412975581693765593890625 : Int) * 1886411018873068961270110050817007962443904137677396074228220628115423041 := rfl
  have hBridge19 : (q11EdgeS002G033082P01LogP2 * (q11EdgeS002G033082P01LogY ^ 2)) = q11EdgeS002G033082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082P01LogY ^ 2) 2 q11EdgeS002G033082P01LogP2 q11EdgeS002G033082P01LogP3 q11EdgeS002G033082P01LogP2_exact hBridge19
theorem q11EdgeS002G033082P01LogP4_exact : (q11EdgeS002G033082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G033082P01LogP4 := by
  have hBridge1 : q11EdgeS002G033082P01LogP4 = N3.frac (448956688629939864919354616948153325027538444637074184516706137655175297312890625) (2330854152218961434839124632359575931504295970720031331615390164483747933648529588291800550219521) := rfl
  have hBridge2 : q11EdgeS002G033082P01LogP3 = N3.frac (3084276711170611682485817633086190051412975581693765593890625) (1886411018873068961270110050817007962443904137677396074228220628115423041) := rfl
  have hBridge3 : q11EdgeS002G033082P01LogY = N3.frac (12064950815) (1111576578591) := rfl
  have hInt4 : (1111576578591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1111576578591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1235602490072073599545281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12064950815 : Int) * (12064950815 : Int) * (1235602490072073599545281 : Int) = (145563038168369164225 : Int) * 1111576578591 * 1111576578591 := rfl
  have hBridge8 : (q11EdgeS002G033082P01LogY * q11EdgeS002G033082P01LogY) = N3.frac (145563038168369164225) (1235602490072073599545281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082P01LogY ^ 2) = (q11EdgeS002G033082P01LogY * q11EdgeS002G033082P01LogY) := pow_two q11EdgeS002G033082P01LogY
  have hBridge10 : (q11EdgeS002G033082P01LogY ^ 2) = N3.frac (145563038168369164225) (1235602490072073599545281) := hBridge9.trans hBridge8
  have hInt11 : (1886411018873068961270110050817007962443904137677396074228220628115423041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1235602490072073599545281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2330854152218961434839124632359575931504295970720031331615390164483747933648529588291800550219521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3084276711170611682485817633086190051412975581693765593890625 : Int) * (145563038168369164225 : Int) * (2330854152218961434839124632359575931504295970720031331615390164483747933648529588291800550219521 : Int) = (448956688629939864919354616948153325027538444637074184516706137655175297312890625 : Int) * 1886411018873068961270110050817007962443904137677396074228220628115423041 * 1235602490072073599545281 := rfl
  have hBridge15 : (q11EdgeS002G033082P01LogP3 * (q11EdgeS002G033082P01LogY ^ 2)) = N3.frac (448956688629939864919354616948153325027538444637074184516706137655175297312890625) (2330854152218961434839124632359575931504295970720031331615390164483747933648529588291800550219521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2330854152218961434839124632359575931504295970720031331615390164483747933648529588291800550219521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2330854152218961434839124632359575931504295970720031331615390164483747933648529588291800550219521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (448956688629939864919354616948153325027538444637074184516706137655175297312890625 : Int) * 2330854152218961434839124632359575931504295970720031331615390164483747933648529588291800550219521 = (448956688629939864919354616948153325027538444637074184516706137655175297312890625 : Int) * 2330854152218961434839124632359575931504295970720031331615390164483747933648529588291800550219521 := rfl
  have hBridge19 : (q11EdgeS002G033082P01LogP3 * (q11EdgeS002G033082P01LogY ^ 2)) = q11EdgeS002G033082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082P01LogY ^ 2) 3 q11EdgeS002G033082P01LogP3 q11EdgeS002G033082P01LogP4 q11EdgeS002G033082P01LogP3_exact hBridge19
theorem q11EdgeS002G033082P01LogP5_exact : (q11EdgeS002G033082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G033082P01LogP5 := by
  have hBridge1 : q11EdgeS002G033082P01LogP5 = N3.frac (65351499602984566932817418410780620362765525155208748762224921046734760646347261991156032850087890625) (2880009194476580822866680014790993804724996765273591824299577100230101568826595198998748891928592384485132414350329630401) := rfl
  have hBridge2 : q11EdgeS002G033082P01LogP4 = N3.frac (448956688629939864919354616948153325027538444637074184516706137655175297312890625) (2330854152218961434839124632359575931504295970720031331615390164483747933648529588291800550219521) := rfl
  have hBridge3 : q11EdgeS002G033082P01LogY = N3.frac (12064950815) (1111576578591) := rfl
  have hInt4 : (1111576578591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1111576578591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1235602490072073599545281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12064950815 : Int) * (12064950815 : Int) * (1235602490072073599545281 : Int) = (145563038168369164225 : Int) * 1111576578591 * 1111576578591 := rfl
  have hBridge8 : (q11EdgeS002G033082P01LogY * q11EdgeS002G033082P01LogY) = N3.frac (145563038168369164225) (1235602490072073599545281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082P01LogY ^ 2) = (q11EdgeS002G033082P01LogY * q11EdgeS002G033082P01LogY) := pow_two q11EdgeS002G033082P01LogY
  have hBridge10 : (q11EdgeS002G033082P01LogY ^ 2) = N3.frac (145563038168369164225) (1235602490072073599545281) := hBridge9.trans hBridge8
  have hInt11 : (2330854152218961434839124632359575931504295970720031331615390164483747933648529588291800550219521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1235602490072073599545281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2880009194476580822866680014790993804724996765273591824299577100230101568826595198998748891928592384485132414350329630401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (448956688629939864919354616948153325027538444637074184516706137655175297312890625 : Int) * (145563038168369164225 : Int) * (2880009194476580822866680014790993804724996765273591824299577100230101568826595198998748891928592384485132414350329630401 : Int) = (65351499602984566932817418410780620362765525155208748762224921046734760646347261991156032850087890625 : Int) * 2330854152218961434839124632359575931504295970720031331615390164483747933648529588291800550219521 * 1235602490072073599545281 := rfl
  have hBridge15 : (q11EdgeS002G033082P01LogP4 * (q11EdgeS002G033082P01LogY ^ 2)) = N3.frac (65351499602984566932817418410780620362765525155208748762224921046734760646347261991156032850087890625) (2880009194476580822866680014790993804724996765273591824299577100230101568826595198998748891928592384485132414350329630401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2880009194476580822866680014790993804724996765273591824299577100230101568826595198998748891928592384485132414350329630401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2880009194476580822866680014790993804724996765273591824299577100230101568826595198998748891928592384485132414350329630401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (65351499602984566932817418410780620362765525155208748762224921046734760646347261991156032850087890625 : Int) * 2880009194476580822866680014790993804724996765273591824299577100230101568826595198998748891928592384485132414350329630401 = (65351499602984566932817418410780620362765525155208748762224921046734760646347261991156032850087890625 : Int) * 2880009194476580822866680014790993804724996765273591824299577100230101568826595198998748891928592384485132414350329630401 := rfl
  have hBridge19 : (q11EdgeS002G033082P01LogP4 * (q11EdgeS002G033082P01LogY ^ 2)) = q11EdgeS002G033082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082P01LogY ^ 2) 4 q11EdgeS002G033082P01LogP4 q11EdgeS002G033082P01LogP5 q11EdgeS002G033082P01LogP4_exact hBridge19
theorem q11EdgeS002G033082P01LogP6_exact : (q11EdgeS002G033082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G033082P01LogP6 := by
  have hBridge1 : q11EdgeS002G033082P01LogP6 = N3.frac (9512762831069404798860176173242399513874072703563454774033909581376664947990494873695510574254642518922661612324462890625) (3558546532125730140789751159000756368213706069852477204319076914590688670732512255096348574211005338308659477844529062742480289818701974393687681) := rfl
  have hBridge2 : q11EdgeS002G033082P01LogP5 = N3.frac (65351499602984566932817418410780620362765525155208748762224921046734760646347261991156032850087890625) (2880009194476580822866680014790993804724996765273591824299577100230101568826595198998748891928592384485132414350329630401) := rfl
  have hBridge3 : q11EdgeS002G033082P01LogY = N3.frac (12064950815) (1111576578591) := rfl
  have hInt4 : (1111576578591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1111576578591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1235602490072073599545281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12064950815 : Int) * (12064950815 : Int) * (1235602490072073599545281 : Int) = (145563038168369164225 : Int) * 1111576578591 * 1111576578591 := rfl
  have hBridge8 : (q11EdgeS002G033082P01LogY * q11EdgeS002G033082P01LogY) = N3.frac (145563038168369164225) (1235602490072073599545281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082P01LogY ^ 2) = (q11EdgeS002G033082P01LogY * q11EdgeS002G033082P01LogY) := pow_two q11EdgeS002G033082P01LogY
  have hBridge10 : (q11EdgeS002G033082P01LogY ^ 2) = N3.frac (145563038168369164225) (1235602490072073599545281) := hBridge9.trans hBridge8
  have hInt11 : (2880009194476580822866680014790993804724996765273591824299577100230101568826595198998748891928592384485132414350329630401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1235602490072073599545281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3558546532125730140789751159000756368213706069852477204319076914590688670732512255096348574211005338308659477844529062742480289818701974393687681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (65351499602984566932817418410780620362765525155208748762224921046734760646347261991156032850087890625 : Int) * (145563038168369164225 : Int) * (3558546532125730140789751159000756368213706069852477204319076914590688670732512255096348574211005338308659477844529062742480289818701974393687681 : Int) = (9512762831069404798860176173242399513874072703563454774033909581376664947990494873695510574254642518922661612324462890625 : Int) * 2880009194476580822866680014790993804724996765273591824299577100230101568826595198998748891928592384485132414350329630401 * 1235602490072073599545281 := rfl
  have hBridge15 : (q11EdgeS002G033082P01LogP5 * (q11EdgeS002G033082P01LogY ^ 2)) = N3.frac (9512762831069404798860176173242399513874072703563454774033909581376664947990494873695510574254642518922661612324462890625) (3558546532125730140789751159000756368213706069852477204319076914590688670732512255096348574211005338308659477844529062742480289818701974393687681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3558546532125730140789751159000756368213706069852477204319076914590688670732512255096348574211005338308659477844529062742480289818701974393687681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3558546532125730140789751159000756368213706069852477204319076914590688670732512255096348574211005338308659477844529062742480289818701974393687681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9512762831069404798860176173242399513874072703563454774033909581376664947990494873695510574254642518922661612324462890625 : Int) * 3558546532125730140789751159000756368213706069852477204319076914590688670732512255096348574211005338308659477844529062742480289818701974393687681 = (9512762831069404798860176173242399513874072703563454774033909581376664947990494873695510574254642518922661612324462890625 : Int) * 3558546532125730140789751159000756368213706069852477204319076914590688670732512255096348574211005338308659477844529062742480289818701974393687681 := rfl
  have hBridge19 : (q11EdgeS002G033082P01LogP5 * (q11EdgeS002G033082P01LogY ^ 2)) = q11EdgeS002G033082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082P01LogY ^ 2) 5 q11EdgeS002G033082P01LogP5 q11EdgeS002G033082P01LogP6 q11EdgeS002G033082P01LogP5_exact hBridge19
def q11EdgeS002G033082P01LogPositive : QI := ⟨((1548115704791 : Rat) / 1099511627776), ((1548115704793 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G033082P01LogPositive_exact : logPos q11EdgeS002G033082P01LogArgument q11EdgeS002G033082P01LogK = q11EdgeS002G033082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G033082P01LogArgument q11EdgeS002G033082P01LogK q11EdgeS002G033082P01LogDown q11EdgeS002G033082P01LogUp q11EdgeS002G033082P01LogY q11EdgeS002G033082P01LogH0 q11EdgeS002G033082P01LogP6 q11EdgeS002G033082P01LogPositive
    q11EdgeS002G033082P01LogDown_exact q11EdgeS002G033082P01LogUp_exact q11EdgeS002G033082P01LogY_exact q11EdgeS002G033082P01LogH0_exact q11EdgeS002G033082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G033082P01LogDown = N3.frac (561820764703) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G033082P01LogUp = N3.frac (1123641529407) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G033082P01LogY = N3.frac (12064950815) (1111576578591) := rfl
  have hBridge7 : q11EdgeS002G033082P01LogH0 = N3.frac (73923138978799606226839074962932794318459176614761975964232473090337150523603890693172443781481959693998780716450106904884) (73920235991565574453578120379635507654608250308688856823689145572572606933215943440967888226167204535118398634991793846959) := rfl
  have hBridge8 : q11EdgeS002G033082P01LogP6 = N3.frac (9512762831069404798860176173242399513874072703563454774033909581376664947990494873695510574254642518922661612324462890625) (3558546532125730140789751159000756368213706069852477204319076914590688670732512255096348574211005338308659477844529062742480289818701974393687681) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (561820764703 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 561820764702 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G033082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1111576578591 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1111576578590 rfl
  have hInt15 : (0 : Int) * 1111576578591 ≤ (12064950815 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12064950815 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G033082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1111576578591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (73920235991565574453578120379635507654608250308688856823689145572572606933215943440967888226167204535118398634991793846959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (82168003012143757584727841409331967630366829832573279067243444154104394104753663642683252775941453214637808259779022855764291089854769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12064950815 : Int) * (73923138978799606226839074962932794318459176614761975964232473090337150523603890693172443781481959693998780716450106904884 : Int) * (82168003012143757584727841409331967630366829832573279067243444154104394104753663642683252775941453214637808259779022855764291089854769 : Int) = (891879035869626576868181172347882111602721412442501442940676987060728772834532437755761790536932451517907740013941001208917343280460 : Int) * 1111576578591 * 73920235991565574453578120379635507654608250308688856823689145572572606933215943440967888226167204535118398634991793846959 := rfl
  have hBridge21 : (q11EdgeS002G033082P01LogY * q11EdgeS002G033082P01LogH0) = N3.frac (891879035869626576868181172347882111602721412442501442940676987060728772834532437755761790536932451517907740013941001208917343280460) (82168003012143757584727841409331967630366829832573279067243444154104394104753663642683252775941453214637808259779022855764291089854769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (82168003012143757584727841409331967630366829832573279067243444154104394104753663642683252775941453214637808259779022855764291089854769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (82168003012143757584727841409331967630366829832573279067243444154104394104753663642683252775941453214637808259779022855764291089854769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (891879035869626576868181172347882111602721412442501442940676987060728772834532437755761790536932451517907740013941001208917343280460 : Int) * (82168003012143757584727841409331967630366829832573279067243444154104394104753663642683252775941453214637808259779022855764291089854769 : Int) = (1783758071739253153736362344695764223205442824885002885881353974121457545669064875511523581073864903035815480027882002417834686560920 : Int) * 1 * 82168003012143757584727841409331967630366829832573279067243444154104394104753663642683252775941453214637808259779022855764291089854769 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G033082P01LogY * q11EdgeS002G033082P01LogH0)) = N3.frac (1783758071739253153736362344695764223205442824885002885881353974121457545669064875511523581073864903035815480027882002417834686560920) (82168003012143757584727841409331967630366829832573279067243444154104394104753663642683252775941453214637808259779022855764291089854769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1111576578591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3558546532125730140789751159000756368213706069852477204319076914590688670732512255096348574211005338308659477844529062742480289818701974393687681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3955596978937187176136836324000337598160146379438745862882820364592090439799311730265976951178590371255576165090106182990950211869926832381231844113405037471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12064950815 : Int) * (9512762831069404798860176173242399513874072703563454774033909581376664947990494873695510574254642518922661612324462890625 : Int) * (3955596978937187176136836324000337598160146379438745862882820364592090439799311730265976951178590371255576165090106182990950211869926832381231844113405037471 : Int) = (114771015671612522749572993592404469207470597272227157080196058241466702586239853738645972364694667276209619141583242596683349609375 : Int) * 1111576578591 * 3558546532125730140789751159000756368213706069852477204319076914590688670732512255096348574211005338308659477844529062742480289818701974393687681 := rfl
  have hBridge31 : (q11EdgeS002G033082P01LogY * q11EdgeS002G033082P01LogP6) = N3.frac (114771015671612522749572993592404469207470597272227157080196058241466702586239853738645972364694667276209619141583242596683349609375) (3955596978937187176136836324000337598160146379438745862882820364592090439799311730265976951178590371255576165090106182990950211869926832381231844113405037471) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1111576578591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1111576578591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1235602490072073599545281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (12064950815 : Int) * (12064950815 : Int) * (1235602490072073599545281 : Int) = (145563038168369164225 : Int) * 1111576578591 * 1111576578591 := rfl
  have hBridge36 : (q11EdgeS002G033082P01LogY * q11EdgeS002G033082P01LogY) = N3.frac (145563038168369164225) (1235602490072073599545281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G033082P01LogY ^ 2) = (q11EdgeS002G033082P01LogY * q11EdgeS002G033082P01LogY) := pow_two q11EdgeS002G033082P01LogY
  have hBridge38 : (q11EdgeS002G033082P01LogY ^ 2) = N3.frac (145563038168369164225) (1235602490072073599545281) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1235602490072073599545281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1235602490072073599545281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1235602490072073599545281 - (145563038168369164225 : Int) * 1) * (1235602490072073599545281 : Int) = (1235456927033905230381056 : Int) * 1 * 1235602490072073599545281 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G033082P01LogY ^ 2)) = N3.frac (1235456927033905230381056) (1235602490072073599545281) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (3955596978937187176136836324000337598160146379438745862882820364592090439799311730265976951178590371255576165090106182990950211869926832381231844113405037471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1235602490072073599545281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3955130980593342681815798903715059045145563077114965680490831159850755079719758187962329814339909332831692507202889217987508343748457957151277557730294890496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1235456927033905230381056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (114771015671612522749572993592404469207470597272227157080196058241466702586239853738645972364694667276209619141583242596683349609375 : Int) * 1235602490072073599545281 * (3955130980593342681815798903715059045145563077114965680490831159850755079719758187962329814339909332831692507202889217987508343748457957151277557730294890496 : Int) = (114771015671612522749572993592404469207470597272227157080196058241466702586239853738645972364694667276209619141583242596683349609375 : Int) * 3955596978937187176136836324000337598160146379438745862882820364592090439799311730265976951178590371255576165090106182990950211869926832381231844113405037471 * (1235456927033905230381056 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G033082P01LogY * q11EdgeS002G033082P01LogP6) / ((1 : Rat) - (q11EdgeS002G033082P01LogY ^ 2))) = N3.frac (114771015671612522749572993592404469207470597272227157080196058241466702586239853738645972364694667276209619141583242596683349609375) (3955130980593342681815798903715059045145563077114965680490831159850755079719758187962329814339909332831692507202889217987508343748457957151277557730294890496) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (3955130980593342681815798903715059045145563077114965680490831159850755079719758187962329814339909332831692507202889217987508343748457957151277557730294890496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1977565490296671340907899451857529522572781538557482840245415579925377539859879093981164907169954666415846253601444608993754171874228978575638778865147445248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (114771015671612522749572993592404469207470597272227157080196058241466702586239853738645972364694667276209619141583242596683349609375 : Int) * (1977565490296671340907899451857529522572781538557482840245415579925377539859879093981164907169954666415846253601444608993754171874228978575638778865147445248 : Int) = (114771015671612522749572993592404469207470597272227157080196058241466702586239853738645972364694667276209619141583242596683349609375 : Int) * 1 * 3955130980593342681815798903715059045145563077114965680490831159850755079719758187962329814339909332831692507202889217987508343748457957151277557730294890496 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G033082P01LogY * q11EdgeS002G033082P01LogP6) / ((1 : Rat) - (q11EdgeS002G033082P01LogY ^ 2)))) = N3.frac (114771015671612522749572993592404469207470597272227157080196058241466702586239853738645972364694667276209619141583242596683349609375) (1977565490296671340907899451857529522572781538557482840245415579925377539859879093981164907169954666415846253601444608993754171874228978575638778865147445248) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS002G033082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G033082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G033082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G033082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1123641529407 : Int) * 549755813888 - (561820764703 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS002G033082P01LogUp - q11EdgeS002G033082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1123641529406 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (561820764703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1123641529406 : Int) = (1 : Int) * 1099511627776 * (561820764703 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G033082P01LogUp - q11EdgeS002G033082P01LogDown) / q11EdgeS002G033082P01LogDown) = N3.frac (1) (1123641529406) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (82168003012143757584727841409331967630366829832573279067243444154104394104753663642683252775941453214637808259779022855764291089854769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (1977565490296671340907899451857529522572781538557482840245415579925377539859879093981164907169954666415846253601444608993754171874228978575638778865147445248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (13842958432076699386355296163002706658009470769902379881717909059477642779019153657868154350189682664910923775210112262956279203119602850029471452056032116736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((1783758071739253153736362344695764223205442824885002885881353974121457545669064875511523581073864903035815480027882002417834686560920 : Int) * 1977565490296671340907899451857529522572781538557482840245415579925377539859879093981164907169954666415846253601444608993754171874228978575638778865147445248 - (114771015671612522749572993592404469207470597272227157080196058241466702586239853738645972364694667276209619141583242596683349609375 : Int) * 82168003012143757584727841409331967630366829832573279067243444154104394104753663642683252775941453214637808259779022855764291089854769) * (13842958432076699386355296163002706658009470769902379881717909059477642779019153657868154350189682664910923775210112262956279203119602850029471452056032116736 : Int) = (300512218074941178403168158129254824829843153590031098874778034288980573912583029906739003129422339910219338132327537083447165775607499865846775389337906855 : Int) * 82168003012143757584727841409331967630366829832573279067243444154104394104753663642683252775941453214637808259779022855764291089854769 * 1977565490296671340907899451857529522572781538557482840245415579925377539859879093981164907169954666415846253601444608993754171874228978575638778865147445248 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G033082P01LogY * q11EdgeS002G033082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G033082P01LogY * q11EdgeS002G033082P01LogP6) / ((1 : Rat) - (q11EdgeS002G033082P01LogY ^ 2))))) = N3.frac (300512218074941178403168158129254824829843153590031098874778034288980573912583029906739003129422339910219338132327537083447165775607499865846775389337906855) (13842958432076699386355296163002706658009470769902379881717909059477642779019153657868154350189682664910923775210112262956279203119602850029471452056032116736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G033082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (13842958432076699386355296163002706658009470769902379881717909059477642779019153657868154350189682664910923775210112262956279203119602850029471452056032116736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (6600836959875440304925582963467934922222838768912496510371164827097722424993111447271420645804253895240270507435852176168574906883050370230422712352768000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((300512218074941178403168158129254824829843153590031098874778034288980573912583029906739003129422339910219338132327537083447165775607499865846775389337906855 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 13842958432076699386355296163002706658009470769902379881717909059477642779019153657868154350189682664910923775210112262956279203119602850029471452056032116736) * (6600836959875440304925582963467934922222838768912496510371164827097722424993111447271420645804253895240270507435852176168574906883050370230422712352768000000000000000000000 : Int) = (9293998448219257311875672062190612986250528432534101630504890967341500379657990628417054416587708681526830546848864873072257081118739598927176142783851868555996312052754387 : Int) * 13842958432076699386355296163002706658009470769902379881717909059477642779019153657868154350189682664910923775210112262956279203119602850029471452056032116736 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G033082P01LogY * q11EdgeS002G033082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G033082P01LogY * q11EdgeS002G033082P01LogP6) / ((1 : Rat) - (q11EdgeS002G033082P01LogY ^ 2))))) + ((q11EdgeS002G033082P01LogK : Rat) * L2.lo)) = N3.frac (9293998448219257311875672062190612986250528432534101630504890967341500379657990628417054416587708681526830546848864873072257081118739598927176142783851868555996312052754387) (6600836959875440304925582963467934922222838768912496510371164827097722424993111447271420645804253895240270507435852176168574906883050370230422712352768000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (82168003012143757584727841409331967630366829832573279067243444154104394104753663642683252775941453214637808259779022855764291089854769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1977565490296671340907899451857529522572781538557482840245415579925377539859879093981164907169954666415846253601444608993754171874228978575638778865147445248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (13842958432076699386355296163002706658009470769902379881717909059477642779019153657868154350189682664910923775210112262956279203119602850029471452056032116736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((1783758071739253153736362344695764223205442824885002885881353974121457545669064875511523581073864903035815480027882002417834686560920 : Int) * 1977565490296671340907899451857529522572781538557482840245415579925377539859879093981164907169954666415846253601444608993754171874228978575638778865147445248 + (114771015671612522749572993592404469207470597272227157080196058241466702586239853738645972364694667276209619141583242596683349609375 : Int) * 82168003012143757584727841409331967630366829832573279067243444154104394104753663642683252775941453214637808259779022855764291089854769) * (13842958432076699386355296163002706658009470769902379881717909059477642779019153657868154350189682664910923775210112262956279203119602850029471452056032116736 : Int) = (300512218074941178403169764923474227405161647611941392537346938877342385092782152651554383663258547268171679175940642808789032710275482031243128956232438105 : Int) * 82168003012143757584727841409331967630366829832573279067243444154104394104753663642683252775941453214637808259779022855764291089854769 * 1977565490296671340907899451857529522572781538557482840245415579925377539859879093981164907169954666415846253601444608993754171874228978575638778865147445248 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G033082P01LogY * q11EdgeS002G033082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G033082P01LogY * q11EdgeS002G033082P01LogP6) / ((1 : Rat) - (q11EdgeS002G033082P01LogY ^ 2))))) = N3.frac (300512218074941178403169764923474227405161647611941392537346938877342385092782152651554383663258547268171679175940642808789032710275482031243128956232438105) (13842958432076699386355296163002706658009470769902379881717909059477642779019153657868154350189682664910923775210112262956279203119602850029471452056032116736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (13842958432076699386355296163002706658009470769902379881717909059477642779019153657868154350189682664910923775210112262956279203119602850029471452056032116736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1123641529406 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (13842958432076699386355296163002706658009470769902379881717909059477642779019153657868154350189682664910923775210112262956279203119602850029471452056032116736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((300512218074941178403169764923474227405161647611941392537346938877342385092782152651554383663258547268171679175940642808789032710275482031243128956232438105 : Int) * 1123641529406 + (1 : Int) * 13842958432076699386355296163002706658009470769902379881717909059477642779019153657868154350189682664910923775210112262956279203119602850029471452056032116736) * (13842958432076699386355296163002706658009470769902379881717909059477642779019153657868154350189682664910923775210112262956279203119602850029471452056032116736 : Int) = (300512218087260906777213235923106216743241834381852879976966408461073305035029044527038736250249399935269387062518101600150297886211859816804162157499683161 : Int) * 13842958432076699386355296163002706658009470769902379881717909059477642779019153657868154350189682664910923775210112262956279203119602850029471452056032116736 * 1123641529406 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G033082P01LogY * q11EdgeS002G033082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G033082P01LogY * q11EdgeS002G033082P01LogP6) / ((1 : Rat) - (q11EdgeS002G033082P01LogY ^ 2))))) + ((q11EdgeS002G033082P01LogUp - q11EdgeS002G033082P01LogDown) / q11EdgeS002G033082P01LogDown)) = N3.frac (300512218087260906777213235923106216743241834381852879976966408461073305035029044527038736250249399935269387062518101600150297886211859816804162157499683161) (13842958432076699386355296163002706658009470769902379881717909059477642779019153657868154350189682664910923775210112262956279203119602850029471452056032116736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G033082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (13842958432076699386355296163002706658009470769902379881717909059477642779019153657868154350189682664910923775210112262956279203119602850029471452056032116736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (6600836959875440304925582963467934922222838768912496510371164827097722424993111447271420645804253895240270507435852176168574906883050370230422712352768000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((300512218087260906777213235923106216743241834381852879976966408461073305035029044527038736250249399935269387062518101600150297886211859816804162157499683161 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 13842958432076699386355296163002706658009470769902379881717909059477642779019153657868154350189682664910923775210112262956279203119602850029471452056032116736) * (6600836959875440304925582963467934922222838768912496510371164827097722424993111447271420645804253895240270507435852176168574906883050370230422712352768000000000000000000000 : Int) = (9293998448225131816156587796795450780881584871513168095128441056086568687003324601700466882006936933623381658847694681234242945596385751650903342898293254781724796637616173 : Int) * 13842958432076699386355296163002706658009470769902379881717909059477642779019153657868154350189682664910923775210112262956279203119602850029471452056032116736 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G033082P01LogY * q11EdgeS002G033082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G033082P01LogY * q11EdgeS002G033082P01LogP6) / ((1 : Rat) - (q11EdgeS002G033082P01LogY ^ 2))))) + ((q11EdgeS002G033082P01LogUp - q11EdgeS002G033082P01LogDown) / q11EdgeS002G033082P01LogDown)) + ((q11EdgeS002G033082P01LogK : Rat) * L2.hi)) = N3.frac (9293998448225131816156587796795450780881584871513168095128441056086568687003324601700466882006936933623381658847694681234242945596385751650903342898293254781724796637616173) (6600836959875440304925582963467934922222838768912496510371164827097722424993111447271420645804253895240270507435852176168574906883050370230422712352768000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (6600836959875440304925582963467934922222838768912496510371164827097722424993111447271420645804253895240270507435852176168574906883050370230422712352768000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1548115704791 : Int) * 6600836959875440304925582963467934922222838768912496510371164827097722424993111447271420645804253895240270507435852176168574906883050370230422712352768000000000000000000000 ≤ (9293998448219257311875672062190612986250528432534101630504890967341500379657990628417054416587708681526830546848864873072257081118739598927176142783851868555996312052754387 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1124600298893466537463111253231014704011564625664486925032130716782912503583256830440691843853778679370146118640577331877130632664481631486669983551207670576824034695053312 rfl
  have hInt114 : (9293998448219257311875672062190612986250528432534101630504890967341500379657990628417054416587708681526830546848864873072257081118739598927176142783851868555996312052754387 : Int) * 1099511627776 < ((1548115704791 : Int)+1) * 6600836959875440304925582963467934922222838768912496510371164827097722424993111447271420645804253895240270507435852176168574906883050370230422712352768000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5476236660981973767462471710236920218211274143248009585339034110314809921409854616830728801950475215870124388795274844291444274218568738743752728801560329423175965304946687 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G033082P01LogY * q11EdgeS002G033082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G033082P01LogY * q11EdgeS002G033082P01LogP6) / ((1 : Rat) - (q11EdgeS002G033082P01LogY ^ 2))))) + ((q11EdgeS002G033082P01LogK : Rat) * L2.lo))) = N3.frac (1548115704791) 1099511627776 := root129_rdn_cert (1548115704791 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (6600836959875440304925582963467934922222838768912496510371164827097722424993111447271420645804253895240270507435852176168574906883050370230422712352768000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1548115704793 : Int)-1) * 6600836959875440304925582963467934922222838768912496510371164827097722424993111447271420645804253895240270507435852176168574906883050370230422712352768000000000000000000000 < (9293998448225131816156587796795450780881584871513168095128441056086568687003324601700466882006936933623381658847694681234242945596385751650903342898293254781724796637616173 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 982849103304765959793543989001938366188109963885067554620277591262404401788680616274236910415722653546122990579613692227813071990621076852589325191070727887929967533621247 rfl
  have hInt118 : (9293998448225131816156587796795450780881584871513168095128441056086568687003324601700466882006936933623381658847694681234242945596385751650903342898293254781724796637616173 : Int) * 1099511627776 ≤ (1548115704793 : Int) * 6600836959875440304925582963467934922222838768912496510371164827097722424993111447271420645804253895240270507435852176168574906883050370230422712352768000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5617987856570674345132038974465996556034728805027428955750887235835318023204430830997183735388531241694147516856238483940761834892429293377833387161697272112070032466378752 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G033082P01LogY * q11EdgeS002G033082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G033082P01LogY * q11EdgeS002G033082P01LogP6) / ((1 : Rat) - (q11EdgeS002G033082P01LogY ^ 2))))) + ((q11EdgeS002G033082P01LogUp - q11EdgeS002G033082P01LogDown) / q11EdgeS002G033082P01LogDown)) + ((q11EdgeS002G033082P01LogK : Rat) * L2.hi))) = N3.frac (1548115704793) 1099511627776 := root129_rup_cert (1548115704793 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G033082P01LogPositive.lo = N3.frac (1548115704791) (1099511627776) := rfl
  have hBridge121 : q11EdgeS002G033082P01LogPositive.hi = N3.frac (1548115704793) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1548115704791 : Int) * 1099511627776 = (1548115704791 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G033082P01LogY * q11EdgeS002G033082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G033082P01LogY * q11EdgeS002G033082P01LogP6) / ((1 : Rat) - (q11EdgeS002G033082P01LogY ^ 2))))) + ((q11EdgeS002G033082P01LogK : Rat) * L2.lo))) = q11EdgeS002G033082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1548115704793 : Int) * 1099511627776 = (1548115704793 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G033082P01LogY * q11EdgeS002G033082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G033082P01LogY * q11EdgeS002G033082P01LogP6) / ((1 : Rat) - (q11EdgeS002G033082P01LogY ^ 2))))) + ((q11EdgeS002G033082P01LogUp - q11EdgeS002G033082P01LogDown) / q11EdgeS002G033082P01LogDown)) + ((q11EdgeS002G033082P01LogK : Rat) * L2.hi))) = q11EdgeS002G033082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G033082P01LogValue : QI := ⟨((1548115704791 : Rat) / 1099511627776), ((1548115704793 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G033082P01LogValue_exact : logI q11EdgeS002G033082P01LogArgument = q11EdgeS002G033082P01LogValue := by
  refine q11LogI082_exact q11EdgeS002G033082P01LogArgument q11EdgeS002G033082P01LogK q11EdgeS002G033082P01LogPositive q11EdgeS002G033082P01LogValue q11EdgeS002G033082P01LogK_exact q11EdgeS002G033082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G033082P01LogArgument = N3.frac (1509867604018332405922760328756301) (369360900156925575545416900000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (369360900156925575545416900000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 369360900156925575545416899999999 rfl
  have hInt7 : (0 : Int) * 369360900156925575545416900000000 < (1509867604018332405922760328756301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1509867604018332405922760328756300 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G033082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G033082P01LogPositive.lo = N3.frac (1548115704791) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G033082P01LogPositive.hi = N3.frac (1548115704793) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G033082P01LogValue.lo = N3.frac (1548115704791) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G033082P01LogValue.hi = N3.frac (1548115704793) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1548115704791 : Int) * 1099511627776 = (1548115704791 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G033082P01LogPositive.lo = q11EdgeS002G033082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1548115704793 : Int) * 1099511627776 = (1548115704793 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G033082P01LogPositive.hi = q11EdgeS002G033082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G033082P01AtanMagnitude : Rat := ((5524225735805093 : Rat) / 544568261718750)
def q11EdgeS002G033082P01AtanReduced : Rat := ((544568261718750 : Rat) / 5524225735805093)
def q11EdgeS002G033082P01AtanRatio : Rat := ((544568261718750 : Rat) / 5524225735805093)
def q11EdgeS002G033082P01AtanDown : Rat := ((108387883571 : Rat) / 1099511627776)
def q11EdgeS002G033082P01AtanUp : Rat := ((27096970893 : Rat) / 274877906944)
def q11EdgeS002G033082P01AtanIndex : Nat := 0
theorem q11EdgeS002G033082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G033082P01AtanArgument = q11EdgeS002G033082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS002G033082P01AtanArgument = N3.frac (5524225735805093) (544568261718750) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (544568261718750 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 544568261718749 rfl
  have hInt5 : (0 : Int) * 544568261718750 ≤ (5524225735805093 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5524225735805093 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G033082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G033082P01AtanMagnitude = N3.frac (5524225735805093) (544568261718750) := rfl
  have hInt8 : (544568261718750 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (544568261718750 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5524225735805093 : Int) * 544568261718750 = (5524225735805093 : Int) * 544568261718750 := rfl
  have hBridge11 : q11EdgeS002G033082P01AtanArgument = q11EdgeS002G033082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G033082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS002G033082P01AtanMagnitude = q11EdgeS002G033082P01AtanReduced := by
  have hBridge1 : q11EdgeS002G033082P01AtanMagnitude = N3.frac (5524225735805093) (544568261718750) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (544568261718750 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 544568261718749 rfl
  have hInt5 : (1 : Int) * 544568261718750 < (5524225735805093 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4979657474086342 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G033082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (544568261718750 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5524225735805093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5524225735805093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 544568261718750 * (5524225735805093 : Int) = (544568261718750 : Int) * 1 * (5524225735805093 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G033082P01AtanMagnitude) = N3.frac (544568261718750) (5524225735805093) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G033082P01AtanReduced = N3.frac (544568261718750) (5524225735805093) := rfl
  have hInt14 : (5524225735805093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5524225735805093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (544568261718750 : Int) * 5524225735805093 = (544568261718750 : Int) * 5524225735805093 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G033082P01AtanMagnitude) = q11EdgeS002G033082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G033082P01AtanIndex_exact : atIdx q11EdgeS002G033082P01AtanReduced = q11EdgeS002G033082P01AtanIndex := by
  have hBridge1 : q11EdgeS002G033082P01AtanReduced = N3.frac (544568261718750) (5524225735805093) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (5524225735805093 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5524225735805092 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (544568261718750 : Int) * 8 < (1 : Int) * 5524225735805093 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1167679642055092 rfl
  have hBridge13 : q11EdgeS002G033082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G033082P01AtanIndex]
theorem q11EdgeS002G033082P01AtanRatio_exact : (q11EdgeS002G033082P01AtanReduced - (q11EdgeS002G033082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS002G033082P01AtanReduced * ((q11EdgeS002G033082P01AtanIndex : Rat) / 4)) = q11EdgeS002G033082P01AtanRatio := by
  have hBridge1 : q11EdgeS002G033082P01AtanReduced = N3.frac (544568261718750) (5524225735805093) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G033082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G033082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G033082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G033082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5524225735805093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5524225735805093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((544568261718750 : Int) * 1 - (0 : Int) * 5524225735805093) * (5524225735805093 : Int) = (544568261718750 : Int) * 5524225735805093 * 1 := rfl
  have hBridge16 : (q11EdgeS002G033082P01AtanReduced - ((q11EdgeS002G033082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (544568261718750) (5524225735805093) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5524225735805093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (544568261718750 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5524225735805093 * 1 := rfl
  have hBridge22 : (q11EdgeS002G033082P01AtanReduced * ((q11EdgeS002G033082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G033082P01AtanReduced * ((q11EdgeS002G033082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5524225735805093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5524225735805093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (544568261718750 : Int) * 1 * (5524225735805093 : Int) = (544568261718750 : Int) * 5524225735805093 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G033082P01AtanReduced - ((q11EdgeS002G033082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G033082P01AtanReduced * ((q11EdgeS002G033082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (544568261718750) (5524225735805093) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G033082P01AtanRatio = N3.frac (544568261718750) (5524225735805093) := rfl
  have hInt35 : (5524225735805093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (5524225735805093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (544568261718750 : Int) * 5524225735805093 = (544568261718750 : Int) * 5524225735805093 := rfl
  have hBridge38 : ((q11EdgeS002G033082P01AtanReduced - ((q11EdgeS002G033082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G033082P01AtanReduced * ((q11EdgeS002G033082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G033082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G033082P01AtanDown_exact : rdn q11EdgeS002G033082P01AtanRatio = q11EdgeS002G033082P01AtanDown := by
  have hBridge1 : q11EdgeS002G033082P01AtanRatio = N3.frac (544568261718750) (5524225735805093) := rfl
  have hInt2 : 0 < (5524225735805093 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (108387883571 : Int) * 5524225735805093 ≤ (544568261718750 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5165373967172897 rfl
  have hInt4 : (544568261718750 : Int) * 1099511627776 < ((108387883571 : Int)+1) * 5524225735805093 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 358851768632195 rfl
  have hBridge5 : (rdn q11EdgeS002G033082P01AtanRatio) = N3.frac (108387883571) 1099511627776 := root129_rdn_cert (108387883571 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G033082P01AtanDown = N3.frac (108387883571) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (108387883571 : Int) * 1099511627776 = (108387883571 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G033082P01AtanRatio) = q11EdgeS002G033082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G033082P01AtanUp_exact : rup q11EdgeS002G033082P01AtanRatio = q11EdgeS002G033082P01AtanUp := by
  have hBridge1 : q11EdgeS002G033082P01AtanRatio = N3.frac (544568261718750) (5524225735805093) := rfl
  have hInt2 : 0 < (5524225735805093 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((108387883572 : Int)-1) * 5524225735805093 < (544568261718750 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5165373967172896 rfl
  have hInt4 : (544568261718750 : Int) * 1099511627776 ≤ (108387883572 : Int) * 5524225735805093 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 358851768632196 rfl
  have hBridge5 : (rup q11EdgeS002G033082P01AtanRatio) = N3.frac (108387883572) 1099511627776 := root129_rup_cert (108387883572 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G033082P01AtanUp = N3.frac (27096970893) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (108387883572 : Int) * 274877906944 = (27096970893 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G033082P01AtanRatio) = q11EdgeS002G033082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G033082P01AtanH0 : Rat := ((810789157792491302829673914702528851074945370011216065644193221025219384310526582160008523403126892404521866826389229444263 : Rat) / (315 * 2 ^ 400))
def q11EdgeS002G033082P01AtanH1 : Rat := ((222979969061439746844892845658530449963691235913152335679967116741916736331516770430224723553573297 : Rat) / (315 * 2 ^ 320))
def q11EdgeS002G033082P01AtanH2 : Rat := ((110544525282844186472527818865198356171419975351284550335149159588292724663 : Rat) / (315 * 2 ^ 240))
def q11EdgeS002G033082P01AtanH3 : Rat := ((13054888520138457682190786783432748851079385966445 : Rat) / (63 * 2 ^ 160))
def q11EdgeS002G033082P01AtanH4 : Rat := ((1199313874183265005123597 : Rat) / (9 * 2 ^ 80))
def q11EdgeS002G033082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G033082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G033082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G033082P01AtanP1 : Rat := ((11747933305000651712041 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G033082P01AtanP2 : Rat := ((138013936938743535564183467275738584384385681 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G033082P01AtanP3 : Rat := ((1621378526316924871652451714180565024056834192087617303720695684921 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G033082P01AtanP4 : Rat := ((19047846789331477356777307453247148912184711182763248093985985261777036925383759757833761 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G033082P01AtanP5 : Rat := ((223772833684936995235645228212360641725972129027285295041209640620504716546211019797195549720090136506120016201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G033082P01AtanP6 : Rat := ((2628868325601643038605624063520438625231350846436649474410295571977028819336814676668758401808959063980027871576433846389749306776241 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G033082P01AtanH6_exact : hsum (-q11EdgeS002G033082P01AtanDown ^ 2) 6 0 = q11EdgeS002G033082P01AtanH6 := by
  have hBridge1 : q11EdgeS002G033082P01AtanDown = N3.frac (108387883571) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (108387883571 : Int) * (108387883571 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11747933305000651712041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G033082P01AtanDown * q11EdgeS002G033082P01AtanDown) = N3.frac (11747933305000651712041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P01AtanDown ^ 2) = (q11EdgeS002G033082P01AtanDown * q11EdgeS002G033082P01AtanDown) := pow_two q11EdgeS002G033082P01AtanDown
  have hBridge8 : (q11EdgeS002G033082P01AtanDown ^ 2) = N3.frac (11747933305000651712041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G033082P01AtanDown ^ 2)) = N3.frac (-11747933305000651712041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11747933305000651712041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G033082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G033082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G033082P01AtanH5_exact : hsum (-q11EdgeS002G033082P01AtanDown ^ 2) 5 1 = q11EdgeS002G033082P01AtanH5 := by
  have hBridge1 : q11EdgeS002G033082P01AtanDown = N3.frac (108387883571) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (108387883571 : Int) * (108387883571 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11747933305000651712041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G033082P01AtanDown * q11EdgeS002G033082P01AtanDown) = N3.frac (11747933305000651712041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P01AtanDown ^ 2) = (q11EdgeS002G033082P01AtanDown * q11EdgeS002G033082P01AtanDown) := pow_two q11EdgeS002G033082P01AtanDown
  have hBridge8 : (q11EdgeS002G033082P01AtanDown ^ 2) = N3.frac (11747933305000651712041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G033082P01AtanDown ^ 2)) = N3.frac (-11747933305000651712041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11747933305000651712041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G033082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G033082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-11747933305000651712041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G033082P01AtanDown ^ 2)) * q11EdgeS002G033082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G033082P01AtanDown ^ 2)) * q11EdgeS002G033082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G033082P01AtanDown ^ 2)) * q11EdgeS002G033082P01AtanH6)) = q11EdgeS002G033082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G033082P01AtanDown ^ 2) 5 0 q11EdgeS002G033082P01AtanH6 q11EdgeS002G033082P01AtanH5 q11EdgeS002G033082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b53448950aa41de7 : q11EdgeS002G033082P01AtanH4 = N3.frac (1199313874183265005123597) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G033082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082P01AtanH4_exact : hsum (-q11EdgeS002G033082P01AtanDown ^ 2) 4 2 = q11EdgeS002G033082P01AtanH4 := by
  have hBridge1 : q11EdgeS002G033082P01AtanDown = N3.frac (108387883571) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (108387883571 : Int) * (108387883571 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11747933305000651712041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G033082P01AtanDown * q11EdgeS002G033082P01AtanDown) = N3.frac (11747933305000651712041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P01AtanDown ^ 2) = (q11EdgeS002G033082P01AtanDown * q11EdgeS002G033082P01AtanDown) := pow_two q11EdgeS002G033082P01AtanDown
  have hBridge8 : (q11EdgeS002G033082P01AtanDown ^ 2) = N3.frac (11747933305000651712041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G033082P01AtanDown ^ 2)) = N3.frac (-11747933305000651712041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11747933305000651712041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G033082P01AtanH4 = N3.frac (1199313874183265005123597) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b53448950aa41de7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G033082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-11747933305000651712041 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-1067993936818241064731 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G033082P01AtanDown ^ 2)) * q11EdgeS002G033082P01AtanH5) = N3.frac (-1067993936818241064731) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-1067993936818241064731 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1199313874183265005123597 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G033082P01AtanDown ^ 2)) * q11EdgeS002G033082P01AtanH5)) = N3.frac (1199313874183265005123597) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1199313874183265005123597 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1199313874183265005123597 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G033082P01AtanDown ^ 2)) * q11EdgeS002G033082P01AtanH5)) = q11EdgeS002G033082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G033082P01AtanDown ^ 2) 4 1 q11EdgeS002G033082P01AtanH5 q11EdgeS002G033082P01AtanH4 q11EdgeS002G033082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_31cf8d8978dfc2cc : q11EdgeS002G033082P01AtanH3 = N3.frac (13054888520138457682190786783432748851079385966445) (((63 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G033082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082P01AtanH3_exact : hsum (-q11EdgeS002G033082P01AtanDown ^ 2) 3 3 = q11EdgeS002G033082P01AtanH3 := by
  have hBridge1 : q11EdgeS002G033082P01AtanDown = N3.frac (108387883571) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (108387883571 : Int) * (108387883571 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11747933305000651712041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G033082P01AtanDown * q11EdgeS002G033082P01AtanDown) = N3.frac (11747933305000651712041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P01AtanDown ^ 2) = (q11EdgeS002G033082P01AtanDown * q11EdgeS002G033082P01AtanDown) := pow_two q11EdgeS002G033082P01AtanDown
  have hBridge8 : (q11EdgeS002G033082P01AtanDown ^ 2) = N3.frac (11747933305000651712041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G033082P01AtanDown ^ 2)) = N3.frac (-11747933305000651712041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11747933305000651712041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G033082P01AtanH3 = N3.frac (13054888520138457682190786783432748851079385966445) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_31cf8d8978dfc2cc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G033082P01AtanH4 = N3.frac (1199313874183265005123597) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b53448950aa41de7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-11747933305000651712041 : Int) * (1199313874183265005123597 : Int) * (((9 * 2 ^ 160 : Nat) : Int) : Int) = (-14089459405666940234625244430542617974858131477 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G033082P01AtanDown ^ 2)) * q11EdgeS002G033082P01AtanH4) = N3.frac (-14089459405666940234625244430542617974858131477) (((9 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 160 : Nat) : Int) + (-14089459405666940234625244430542617974858131477 : Int) * 7) * (((63 * 2 ^ 160 : Nat) : Int) : Int) = (13054888520138457682190786783432748851079385966445 : Int) * 7 * ((9 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G033082P01AtanDown ^ 2)) * q11EdgeS002G033082P01AtanH4)) = N3.frac (13054888520138457682190786783432748851079385966445) (((63 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (13054888520138457682190786783432748851079385966445 : Int) * ((63 * 2 ^ 160 : Nat) : Int) = (13054888520138457682190786783432748851079385966445 : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G033082P01AtanDown ^ 2)) * q11EdgeS002G033082P01AtanH4)) = q11EdgeS002G033082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G033082P01AtanDown ^ 2) 3 2 q11EdgeS002G033082P01AtanH4 q11EdgeS002G033082P01AtanH3 q11EdgeS002G033082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_363fdeb3834422e5 : q11EdgeS002G033082P01AtanH2 = N3.frac (110544525282844186472527818865198356171419975351284550335149159588292724663) (((315 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G033082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082P01AtanH2_exact : hsum (-q11EdgeS002G033082P01AtanDown ^ 2) 2 4 = q11EdgeS002G033082P01AtanH2 := by
  have hBridge1 : q11EdgeS002G033082P01AtanDown = N3.frac (108387883571) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (108387883571 : Int) * (108387883571 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11747933305000651712041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G033082P01AtanDown * q11EdgeS002G033082P01AtanDown) = N3.frac (11747933305000651712041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P01AtanDown ^ 2) = (q11EdgeS002G033082P01AtanDown * q11EdgeS002G033082P01AtanDown) := pow_two q11EdgeS002G033082P01AtanDown
  have hBridge8 : (q11EdgeS002G033082P01AtanDown ^ 2) = N3.frac (11747933305000651712041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G033082P01AtanDown ^ 2)) = N3.frac (-11747933305000651712041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11747933305000651712041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G033082P01AtanH2 = N3.frac (110544525282844186472527818865198356171419975351284550335149159588292724663) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_363fdeb3834422e5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G033082P01AtanH3 = N3.frac (13054888520138457682190786783432748851079385966445) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_31cf8d8978dfc2cc
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-11747933305000651712041 : Int) * (13054888520138457682190786783432748851079385966445 : Int) * (((63 * 2 ^ 240 : Nat) : Int) : Int) = (-153367959638805258243984736321102065142302030375888805302406218628464245 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G033082P01AtanDown ^ 2)) * q11EdgeS002G033082P01AtanH3) = N3.frac (-153367959638805258243984736321102065142302030375888805302406218628464245) (((63 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 240 : Nat) : Int) + (-153367959638805258243984736321102065142302030375888805302406218628464245 : Int) * 5) * (((315 * 2 ^ 240 : Nat) : Int) : Int) = (110544525282844186472527818865198356171419975351284550335149159588292724663 : Int) * 5 * ((63 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G033082P01AtanDown ^ 2)) * q11EdgeS002G033082P01AtanH3)) = N3.frac (110544525282844186472527818865198356171419975351284550335149159588292724663) (((315 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (110544525282844186472527818865198356171419975351284550335149159588292724663 : Int) * ((315 * 2 ^ 240 : Nat) : Int) = (110544525282844186472527818865198356171419975351284550335149159588292724663 : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G033082P01AtanDown ^ 2)) * q11EdgeS002G033082P01AtanH3)) = q11EdgeS002G033082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G033082P01AtanDown ^ 2) 2 3 q11EdgeS002G033082P01AtanH3 q11EdgeS002G033082P01AtanH2 q11EdgeS002G033082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_f84468a7e382e3df : q11EdgeS002G033082P01AtanH1 = N3.frac (222979969061439746844892845658530449963691235913152335679967116741916736331516770430224723553573297) (((315 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G033082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082P01AtanH1_exact : hsum (-q11EdgeS002G033082P01AtanDown ^ 2) 1 5 = q11EdgeS002G033082P01AtanH1 := by
  have hBridge1 : q11EdgeS002G033082P01AtanDown = N3.frac (108387883571) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (108387883571 : Int) * (108387883571 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11747933305000651712041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G033082P01AtanDown * q11EdgeS002G033082P01AtanDown) = N3.frac (11747933305000651712041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P01AtanDown ^ 2) = (q11EdgeS002G033082P01AtanDown * q11EdgeS002G033082P01AtanDown) := pow_two q11EdgeS002G033082P01AtanDown
  have hBridge8 : (q11EdgeS002G033082P01AtanDown ^ 2) = N3.frac (11747933305000651712041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G033082P01AtanDown ^ 2)) = N3.frac (-11747933305000651712041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11747933305000651712041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G033082P01AtanH1 = N3.frac (222979969061439746844892845658530449963691235913152335679967116741916736331516770430224723553573297) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f84468a7e382e3df
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G033082P01AtanH2 = N3.frac (110544525282844186472527818865198356171419975351284550335149159588292724663) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_363fdeb3834422e5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-11747933305000651712041 : Int) * (110544525282844186472527818865198356171419975351284550335149159588292724663 : Int) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (-1298669710255811806584433489272522069592738934296205164472252079416334875450487322186295574767183 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G033082P01AtanDown ^ 2)) * q11EdgeS002G033082P01AtanH2) = N3.frac (-1298669710255811806584433489272522069592738934296205164472252079416334875450487322186295574767183) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 320 : Nat) : Int) + (-1298669710255811806584433489272522069592738934296205164472252079416334875450487322186295574767183 : Int) * 3) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (222979969061439746844892845658530449963691235913152335679967116741916736331516770430224723553573297 : Int) * 3 * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G033082P01AtanDown ^ 2)) * q11EdgeS002G033082P01AtanH2)) = N3.frac (222979969061439746844892845658530449963691235913152335679967116741916736331516770430224723553573297) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (222979969061439746844892845658530449963691235913152335679967116741916736331516770430224723553573297 : Int) * ((315 * 2 ^ 320 : Nat) : Int) = (222979969061439746844892845658530449963691235913152335679967116741916736331516770430224723553573297 : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G033082P01AtanDown ^ 2)) * q11EdgeS002G033082P01AtanH2)) = q11EdgeS002G033082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G033082P01AtanDown ^ 2) 1 4 q11EdgeS002G033082P01AtanH2 q11EdgeS002G033082P01AtanH1 q11EdgeS002G033082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_803bcf6b5f4e7c3d : q11EdgeS002G033082P01AtanH0 = N3.frac (810789157792491302829673914702528851074945370011216065644193221025219384310526582160008523403126892404521866826389229444263) (((315 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G033082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082P01AtanH0_exact : hsum (-q11EdgeS002G033082P01AtanDown ^ 2) 0 6 = q11EdgeS002G033082P01AtanH0 := by
  have hBridge1 : q11EdgeS002G033082P01AtanDown = N3.frac (108387883571) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (108387883571 : Int) * (108387883571 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11747933305000651712041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G033082P01AtanDown * q11EdgeS002G033082P01AtanDown) = N3.frac (11747933305000651712041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P01AtanDown ^ 2) = (q11EdgeS002G033082P01AtanDown * q11EdgeS002G033082P01AtanDown) := pow_two q11EdgeS002G033082P01AtanDown
  have hBridge8 : (q11EdgeS002G033082P01AtanDown ^ 2) = N3.frac (11747933305000651712041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G033082P01AtanDown ^ 2)) = N3.frac (-11747933305000651712041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11747933305000651712041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G033082P01AtanH0 = N3.frac (810789157792491302829673914702528851074945370011216065644193221025219384310526582160008523403126892404521866826389229444263) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_803bcf6b5f4e7c3d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G033082P01AtanH1 = N3.frac (222979969061439746844892845658530449963691235913152335679967116741916736331516770430224723553573297) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f84468a7e382e3df
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-11747933305000651712041 : Int) * (222979969061439746844892845658530449963691235913152335679967116741916736331516770430224723553573297 : Int) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (-2619553804884902911940624478419889338911954729989340897464476285084616624778394148329762880116524497787632345026230969177 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G033082P01AtanDown ^ 2)) * q11EdgeS002G033082P01AtanH1) = N3.frac (-2619553804884902911940624478419889338911954729989340897464476285084616624778394148329762880116524497787632345026230969177) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 400 : Nat) : Int) + (-2619553804884902911940624478419889338911954729989340897464476285084616624778394148329762880116524497787632345026230969177 : Int) * 1) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (810789157792491302829673914702528851074945370011216065644193221025219384310526582160008523403126892404521866826389229444263 : Int) * 1 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G033082P01AtanDown ^ 2)) * q11EdgeS002G033082P01AtanH1)) = N3.frac (810789157792491302829673914702528851074945370011216065644193221025219384310526582160008523403126892404521866826389229444263) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (810789157792491302829673914702528851074945370011216065644193221025219384310526582160008523403126892404521866826389229444263 : Int) * ((315 * 2 ^ 400 : Nat) : Int) = (810789157792491302829673914702528851074945370011216065644193221025219384310526582160008523403126892404521866826389229444263 : Int) * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G033082P01AtanDown ^ 2)) * q11EdgeS002G033082P01AtanH1)) = q11EdgeS002G033082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G033082P01AtanDown ^ 2) 0 5 q11EdgeS002G033082P01AtanH1 q11EdgeS002G033082P01AtanH0 q11EdgeS002G033082P01AtanH1_exact hBridge33
theorem q11EdgeS002G033082P01AtanP0_exact : (q11EdgeS002G033082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G033082P01AtanP0 := by
  have hBridge1 : q11EdgeS002G033082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G033082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_aa66f8358dfc8159 : q11EdgeS002G033082P01AtanP1 = N3.frac (11747933305000651712041) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G033082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082P01AtanP1_exact : (q11EdgeS002G033082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G033082P01AtanP1 := by
  have hBridge1 : q11EdgeS002G033082P01AtanP1 = N3.frac (11747933305000651712041) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_aa66f8358dfc8159
  have hBridge2 : q11EdgeS002G033082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G033082P01AtanDown = N3.frac (108387883571) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (108387883571 : Int) * (108387883571 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11747933305000651712041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G033082P01AtanDown * q11EdgeS002G033082P01AtanDown) = N3.frac (11747933305000651712041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082P01AtanDown ^ 2) = (q11EdgeS002G033082P01AtanDown * q11EdgeS002G033082P01AtanDown) := pow_two q11EdgeS002G033082P01AtanDown
  have hBridge10 : (q11EdgeS002G033082P01AtanDown ^ 2) = N3.frac (11747933305000651712041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (11747933305000651712041 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11747933305000651712041 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G033082P01AtanP0 * (q11EdgeS002G033082P01AtanDown ^ 2)) = N3.frac (11747933305000651712041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11747933305000651712041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (11747933305000651712041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G033082P01AtanP0 * (q11EdgeS002G033082P01AtanDown ^ 2)) = q11EdgeS002G033082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082P01AtanDown ^ 2) 0 q11EdgeS002G033082P01AtanP0 q11EdgeS002G033082P01AtanP1 q11EdgeS002G033082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_1922027a5c45ab9d : q11EdgeS002G033082P01AtanP2 = N3.frac (138013936938743535564183467275738584384385681) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G033082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082P01AtanP2_exact : (q11EdgeS002G033082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G033082P01AtanP2 := by
  have hBridge1 : q11EdgeS002G033082P01AtanP2 = N3.frac (138013936938743535564183467275738584384385681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1922027a5c45ab9d
  have hBridge2 : q11EdgeS002G033082P01AtanP1 = N3.frac (11747933305000651712041) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_aa66f8358dfc8159
  have hBridge3 : q11EdgeS002G033082P01AtanDown = N3.frac (108387883571) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (108387883571 : Int) * (108387883571 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11747933305000651712041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G033082P01AtanDown * q11EdgeS002G033082P01AtanDown) = N3.frac (11747933305000651712041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082P01AtanDown ^ 2) = (q11EdgeS002G033082P01AtanDown * q11EdgeS002G033082P01AtanDown) := pow_two q11EdgeS002G033082P01AtanDown
  have hBridge10 : (q11EdgeS002G033082P01AtanDown ^ 2) = N3.frac (11747933305000651712041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11747933305000651712041 : Int) * (11747933305000651712041 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (138013936938743535564183467275738584384385681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G033082P01AtanP1 * (q11EdgeS002G033082P01AtanDown ^ 2)) = N3.frac (138013936938743535564183467275738584384385681) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (138013936938743535564183467275738584384385681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (138013936938743535564183467275738584384385681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G033082P01AtanP1 * (q11EdgeS002G033082P01AtanDown ^ 2)) = q11EdgeS002G033082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082P01AtanDown ^ 2) 1 q11EdgeS002G033082P01AtanP1 q11EdgeS002G033082P01AtanP2 q11EdgeS002G033082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_9e3edc3e9a68ef37 : q11EdgeS002G033082P01AtanP3 = N3.frac (1621378526316924871652451714180565024056834192087617303720695684921) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G033082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082P01AtanP3_exact : (q11EdgeS002G033082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G033082P01AtanP3 := by
  have hBridge1 : q11EdgeS002G033082P01AtanP3 = N3.frac (1621378526316924871652451714180565024056834192087617303720695684921) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9e3edc3e9a68ef37
  have hBridge2 : q11EdgeS002G033082P01AtanP2 = N3.frac (138013936938743535564183467275738584384385681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1922027a5c45ab9d
  have hBridge3 : q11EdgeS002G033082P01AtanDown = N3.frac (108387883571) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (108387883571 : Int) * (108387883571 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11747933305000651712041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G033082P01AtanDown * q11EdgeS002G033082P01AtanDown) = N3.frac (11747933305000651712041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082P01AtanDown ^ 2) = (q11EdgeS002G033082P01AtanDown * q11EdgeS002G033082P01AtanDown) := pow_two q11EdgeS002G033082P01AtanDown
  have hBridge10 : (q11EdgeS002G033082P01AtanDown ^ 2) = N3.frac (11747933305000651712041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (138013936938743535564183467275738584384385681 : Int) * (11747933305000651712041 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1621378526316924871652451714180565024056834192087617303720695684921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G033082P01AtanP2 * (q11EdgeS002G033082P01AtanDown ^ 2)) = N3.frac (1621378526316924871652451714180565024056834192087617303720695684921) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1621378526316924871652451714180565024056834192087617303720695684921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1621378526316924871652451714180565024056834192087617303720695684921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G033082P01AtanP2 * (q11EdgeS002G033082P01AtanDown ^ 2)) = q11EdgeS002G033082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082P01AtanDown ^ 2) 2 q11EdgeS002G033082P01AtanP2 q11EdgeS002G033082P01AtanP3 q11EdgeS002G033082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_61de39ee07ed629b : q11EdgeS002G033082P01AtanP4 = N3.frac (19047846789331477356777307453247148912184711182763248093985985261777036925383759757833761) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G033082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082P01AtanP4_exact : (q11EdgeS002G033082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G033082P01AtanP4 := by
  have hBridge1 : q11EdgeS002G033082P01AtanP4 = N3.frac (19047846789331477356777307453247148912184711182763248093985985261777036925383759757833761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_61de39ee07ed629b
  have hBridge2 : q11EdgeS002G033082P01AtanP3 = N3.frac (1621378526316924871652451714180565024056834192087617303720695684921) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9e3edc3e9a68ef37
  have hBridge3 : q11EdgeS002G033082P01AtanDown = N3.frac (108387883571) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (108387883571 : Int) * (108387883571 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11747933305000651712041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G033082P01AtanDown * q11EdgeS002G033082P01AtanDown) = N3.frac (11747933305000651712041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082P01AtanDown ^ 2) = (q11EdgeS002G033082P01AtanDown * q11EdgeS002G033082P01AtanDown) := pow_two q11EdgeS002G033082P01AtanDown
  have hBridge10 : (q11EdgeS002G033082P01AtanDown ^ 2) = N3.frac (11747933305000651712041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1621378526316924871652451714180565024056834192087617303720695684921 : Int) * (11747933305000651712041 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (19047846789331477356777307453247148912184711182763248093985985261777036925383759757833761 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G033082P01AtanP3 * (q11EdgeS002G033082P01AtanDown ^ 2)) = N3.frac (19047846789331477356777307453247148912184711182763248093985985261777036925383759757833761) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19047846789331477356777307453247148912184711182763248093985985261777036925383759757833761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (19047846789331477356777307453247148912184711182763248093985985261777036925383759757833761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G033082P01AtanP3 * (q11EdgeS002G033082P01AtanDown ^ 2)) = q11EdgeS002G033082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082P01AtanDown ^ 2) 3 q11EdgeS002G033082P01AtanP3 q11EdgeS002G033082P01AtanP4 q11EdgeS002G033082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_5a822ec0683d3809 : q11EdgeS002G033082P01AtanP5 = N3.frac (223772833684936995235645228212360641725972129027285295041209640620504716546211019797195549720090136506120016201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G033082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082P01AtanP5_exact : (q11EdgeS002G033082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G033082P01AtanP5 := by
  have hBridge1 : q11EdgeS002G033082P01AtanP5 = N3.frac (223772833684936995235645228212360641725972129027285295041209640620504716546211019797195549720090136506120016201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5a822ec0683d3809
  have hBridge2 : q11EdgeS002G033082P01AtanP4 = N3.frac (19047846789331477356777307453247148912184711182763248093985985261777036925383759757833761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_61de39ee07ed629b
  have hBridge3 : q11EdgeS002G033082P01AtanDown = N3.frac (108387883571) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (108387883571 : Int) * (108387883571 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11747933305000651712041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G033082P01AtanDown * q11EdgeS002G033082P01AtanDown) = N3.frac (11747933305000651712041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082P01AtanDown ^ 2) = (q11EdgeS002G033082P01AtanDown * q11EdgeS002G033082P01AtanDown) := pow_two q11EdgeS002G033082P01AtanDown
  have hBridge10 : (q11EdgeS002G033082P01AtanDown ^ 2) = N3.frac (11747933305000651712041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (19047846789331477356777307453247148912184711182763248093985985261777036925383759757833761 : Int) * (11747933305000651712041 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (223772833684936995235645228212360641725972129027285295041209640620504716546211019797195549720090136506120016201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G033082P01AtanP4 * (q11EdgeS002G033082P01AtanDown ^ 2)) = N3.frac (223772833684936995235645228212360641725972129027285295041209640620504716546211019797195549720090136506120016201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (223772833684936995235645228212360641725972129027285295041209640620504716546211019797195549720090136506120016201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (223772833684936995235645228212360641725972129027285295041209640620504716546211019797195549720090136506120016201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G033082P01AtanP4 * (q11EdgeS002G033082P01AtanDown ^ 2)) = q11EdgeS002G033082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082P01AtanDown ^ 2) 4 q11EdgeS002G033082P01AtanP4 q11EdgeS002G033082P01AtanP5 q11EdgeS002G033082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_be52a0c2a90ee587 : q11EdgeS002G033082P01AtanP6 = N3.frac (2628868325601643038605624063520438625231350846436649474410295571977028819336814676668758401808959063980027871576433846389749306776241) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G033082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082P01AtanP6_exact : (q11EdgeS002G033082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G033082P01AtanP6 := by
  have hBridge1 : q11EdgeS002G033082P01AtanP6 = N3.frac (2628868325601643038605624063520438625231350846436649474410295571977028819336814676668758401808959063980027871576433846389749306776241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_be52a0c2a90ee587
  have hBridge2 : q11EdgeS002G033082P01AtanP5 = N3.frac (223772833684936995235645228212360641725972129027285295041209640620504716546211019797195549720090136506120016201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5a822ec0683d3809
  have hBridge3 : q11EdgeS002G033082P01AtanDown = N3.frac (108387883571) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (108387883571 : Int) * (108387883571 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11747933305000651712041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G033082P01AtanDown * q11EdgeS002G033082P01AtanDown) = N3.frac (11747933305000651712041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082P01AtanDown ^ 2) = (q11EdgeS002G033082P01AtanDown * q11EdgeS002G033082P01AtanDown) := pow_two q11EdgeS002G033082P01AtanDown
  have hBridge10 : (q11EdgeS002G033082P01AtanDown ^ 2) = N3.frac (11747933305000651712041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (223772833684936995235645228212360641725972129027285295041209640620504716546211019797195549720090136506120016201 : Int) * (11747933305000651712041 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (2628868325601643038605624063520438625231350846436649474410295571977028819336814676668758401808959063980027871576433846389749306776241 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G033082P01AtanP5 * (q11EdgeS002G033082P01AtanDown ^ 2)) = N3.frac (2628868325601643038605624063520438625231350846436649474410295571977028819336814676668758401808959063980027871576433846389749306776241) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2628868325601643038605624063520438625231350846436649474410295571977028819336814676668758401808959063980027871576433846389749306776241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (2628868325601643038605624063520438625231350846436649474410295571977028819336814676668758401808959063980027871576433846389749306776241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G033082P01AtanP5 * (q11EdgeS002G033082P01AtanDown ^ 2)) = q11EdgeS002G033082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082P01AtanDown ^ 2) 5 q11EdgeS002G033082P01AtanP5 q11EdgeS002G033082P01AtanP6 q11EdgeS002G033082P01AtanP5_exact hBridge19
def q11EdgeS002G033082P01AtanSeries : QI := ⟨((1381120826000295263510969435393916395632061048371186770314798074121989390973948794392530652655451457033124559393890804304383475775669736153098875491655923721359 : Rat) / (4095 * 2 ^ 520)), ((1381120826013258334433132667962066690382749133395584248692855186538737263243628351784470370735287640284516249435001460199838305611167617396832527957625115057009 : Rat) / (4095 * 2 ^ 520))⟩
def q11EdgeS002G033082P01AtanShifted : QI := ⟨((1381120826000295263510969435393916395632061048371186770314798074121989390973948794392530652655451457033124559393890804304383475775669736153098875491655923721359 : Rat) / (4095 * 2 ^ 520)), ((1381120826013258334433132667962066690382749133395584248692855186538737263243628351784470370735287640284516249435001460199838305611167617396832527957625115057009 : Rat) / (4095 * 2 ^ 520))⟩
def q11EdgeS002G033082P01AtanPositive : QI := ⟨((394773083143192809034987182914982096809945763597771751209633541727594119253997569225013111849811565662029019531233062745952231210493948893756579729476590886679370935493031187 : Rat) / (78105926513671875 * 2 ^ 520)), ((394773083143440059992332031521353736284963602923771835923375854279130011004301893891138442134309202210738820143918882312717728433840051923539612887170764517902691450451036909 : Rat) / (78105926513671875 * 2 ^ 520))⟩
def q11EdgeS002G033082P01AtanValue : QI := ⟨((202383750241 : Rat) / 137438953472), ((809535000965 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_16009fb6fd79d76e : q11EdgeS002G033082P01AtanSeries.lo = N3.frac (1381120826000295263510969435393916395632061048371186770314798074121989390973948794392530652655451457033124559393890804304383475775669736153098875491655923721359) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G033082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_795361a869618926 : q11EdgeS002G033082P01AtanSeries.hi = N3.frac (1381120826013258334433132667962066690382749133395584248692855186538737263243628351784470370735287640284516249435001460199838305611167617396832527957625115057009) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G033082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082P01AtanSeries_exact : atser q11EdgeS002G033082P01AtanRatio = q11EdgeS002G033082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G033082P01AtanRatio q11EdgeS002G033082P01AtanDown q11EdgeS002G033082P01AtanUp q11EdgeS002G033082P01AtanH0 q11EdgeS002G033082P01AtanP6 q11EdgeS002G033082P01AtanSeries
    q11EdgeS002G033082P01AtanDown_exact q11EdgeS002G033082P01AtanUp_exact q11EdgeS002G033082P01AtanH0_exact q11EdgeS002G033082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G033082P01AtanDown = N3.frac (108387883571) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G033082P01AtanUp = N3.frac (27096970893) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G033082P01AtanH0 = N3.frac (810789157792491302829673914702528851074945370011216065644193221025219384310526582160008523403126892404521866826389229444263) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_803bcf6b5f4e7c3d
  have hBridge7 : q11EdgeS002G033082P01AtanP6 = N3.frac (2628868325601643038605624063520438625231350846436649474410295571977028819336814676668758401808959063980027871576433846389749306776241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_be52a0c2a90ee587
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (108387883571 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 108387883571 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G033082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (108387883571 : Int) * (810789157792491302829673914702528851074945370011216065644193221025219384310526582160008523403126892404521866826389229444263 : Int) * (((315 * 2 ^ 440 : Nat) : Int) : Int) = (87879720835441694709132799110673482209579576959961201887167507952708947881381659296859569526985746311280360335502243071333183077903173 : Int) * 1099511627776 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G033082P01AtanDown * q11EdgeS002G033082P01AtanH0) = N3.frac (87879720835441694709132799110673482209579576959961201887167507952708947881381659296859569526985746311280360335502243071333183077903173) (((315 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (108387883571 : Int) * (2628868325601643038605624063520438625231350846436649474410295571977028819336814676668758401808959063980027871576433846389749306776241 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (284937473998800604194689039182649210090426958482627863459721460339143049956790262608777395788397490811372400813761451969875846550741170857036611 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G033082P01AtanDown * q11EdgeS002G033082P01AtanP6) = N3.frac (284937473998800604194689039182649210090426958482627863459721460339143049956790262608777395788397490811372400813761451969875846550741170857036611) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (284937473998800604194689039182649210090426958482627863459721460339143049956790262608777395788397490811372400813761451969875846550741170857036611 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (284937473998800604194689039182649210090426958482627863459721460339143049956790262608777395788397490811372400813761451969875846550741170857036611 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G033082P01AtanDown * q11EdgeS002G033082P01AtanP6) / (13 : Rat)) = N3.frac (284937473998800604194689039182649210090426958482627863459721460339143049956790262608777395788397490811372400813761451969875846550741170857036611) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : ((87879720835441694709132799110673482209579576959961201887167507952708947881381659296859569526985746311280360335502243071333183077903173 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (284937473998800604194689039182649210090426958482627863459721460339143049956790262608777395788397490811372400813761451969875846550741170857036611 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (1381120826000295263510969435393916395632061048371186770314798074121989390973948794392530652655451457033124559393890804304383475775669736153098875491655923721359 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G033082P01AtanDown * q11EdgeS002G033082P01AtanH0) - ((q11EdgeS002G033082P01AtanDown * q11EdgeS002G033082P01AtanP6) / (13 : Rat))) = N3.frac (1381120826000295263510969435393916395632061048371186770314798074121989390973948794392530652655451457033124559393890804304383475775669736153098875491655923721359) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt37 : ((87879720835441694709132799110673482209579576959961201887167507952708947881381659296859569526985746311280360335502243071333183077903173 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (284937473998800604194689039182649210090426958482627863459721460339143049956790262608777395788397490811372400813761451969875846550741170857036611 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (1381120826000474774119588679774559049726746117373543739298642129675969015493962454514003430520894986792471249813101968916896145490410757936425842429295856786289 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G033082P01AtanDown * q11EdgeS002G033082P01AtanH0) + ((q11EdgeS002G033082P01AtanDown * q11EdgeS002G033082P01AtanP6) / (13 : Rat))) = N3.frac (1381120826000474774119588679774559049726746117373543739298642129675969015493962454514003430520894986792471249813101968916896145490410757936425842429295856786289) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((27096970893 : Int) * 1099511627776 - (108387883571 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G033082P01AtanUp - q11EdgeS002G033082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt47 : ((1381120826000474774119588679774559049726746117373543739298642129675969015493962454514003430520894986792471249813101968916896145490410757936425842429295856786289 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 520 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (1381120826013258334433132667962066690382749133395584248692855186538737263243628351784470370735287640284516249435001460199838305611167617396832527957625115057009 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G033082P01AtanDown * q11EdgeS002G033082P01AtanH0) + ((q11EdgeS002G033082P01AtanDown * q11EdgeS002G033082P01AtanP6) / (13 : Rat))) + (q11EdgeS002G033082P01AtanUp - q11EdgeS002G033082P01AtanDown)) = N3.frac (1381120826013258334433132667962066690382749133395584248692855186538737263243628351784470370735287640284516249435001460199838305611167617396832527957625115057009) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G033082P01AtanSeries.lo = N3.frac (1381120826000295263510969435393916395632061048371186770314798074121989390973948794392530652655451457033124559393890804304383475775669736153098875491655923721359) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_16009fb6fd79d76e
  have hBridge52 : q11EdgeS002G033082P01AtanSeries.hi = N3.frac (1381120826013258334433132667962066690382749133395584248692855186538737263243628351784470370735287640284516249435001460199838305611167617396832527957625115057009) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_795361a869618926
  have hInt53 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt54 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (1381120826000295263510969435393916395632061048371186770314798074121989390973948794392530652655451457033124559393890804304383475775669736153098875491655923721359 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (1381120826000295263510969435393916395632061048371186770314798074121989390973948794392530652655451457033124559393890804304383475775669736153098875491655923721359 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G033082P01AtanDown * q11EdgeS002G033082P01AtanH0) - ((q11EdgeS002G033082P01AtanDown * q11EdgeS002G033082P01AtanP6) / (13 : Rat))) = q11EdgeS002G033082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt58 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (1381120826013258334433132667962066690382749133395584248692855186538737263243628351784470370735287640284516249435001460199838305611167617396832527957625115057009 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (1381120826013258334433132667962066690382749133395584248692855186538737263243628351784470370735287640284516249435001460199838305611167617396832527957625115057009 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G033082P01AtanDown * q11EdgeS002G033082P01AtanH0) + ((q11EdgeS002G033082P01AtanDown * q11EdgeS002G033082P01AtanP6) / (13 : Rat))) + (q11EdgeS002G033082P01AtanUp - q11EdgeS002G033082P01AtanDown)) = q11EdgeS002G033082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_36239efe83b8bbf5 : q11EdgeS002G033082P01AtanShifted.lo = N3.frac (1381120826000295263510969435393916395632061048371186770314798074121989390973948794392530652655451457033124559393890804304383475775669736153098875491655923721359) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G033082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8fb5399b7365f9ad : q11EdgeS002G033082P01AtanShifted.hi = N3.frac (1381120826013258334433132667962066690382749133395584248692855186538737263243628351784470370735287640284516249435001460199838305611167617396832527957625115057009) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G033082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082P01AtanShifted_exact : atanS q11EdgeS002G033082P01AtanReduced = q11EdgeS002G033082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G033082P01AtanReduced q11EdgeS002G033082P01AtanRatio q11EdgeS002G033082P01AtanIndex q11EdgeS002G033082P01AtanSeries q11EdgeS002G033082P01AtanShifted
    q11EdgeS002G033082P01AtanIndex_exact q11EdgeS002G033082P01AtanRatio_exact q11EdgeS002G033082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G033082P01AtanSeries.lo = N3.frac (1381120826000295263510969435393916395632061048371186770314798074121989390973948794392530652655451457033124559393890804304383475775669736153098875491655923721359) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_16009fb6fd79d76e
  have hBridge5 : q11EdgeS002G033082P01AtanSeries.hi = N3.frac (1381120826013258334433132667962066690382749133395584248692855186538737263243628351784470370735287640284516249435001460199838305611167617396832527957625115057009) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_795361a869618926
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt8 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt9 : ((0 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (1381120826000295263510969435393916395632061048371186770314798074121989390973948794392530652655451457033124559393890804304383475775669736153098875491655923721359 : Int) * 1) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (1381120826000295263510969435393916395632061048371186770314798074121989390973948794392530652655451457033124559393890804304383475775669736153098875491655923721359 : Int) * 1 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G033082P01AtanSeries.lo) = N3.frac (1381120826000295263510969435393916395632061048371186770314798074121989390973948794392530652655451457033124559393890804304383475775669736153098875491655923721359) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt13 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt14 : ((0 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (1381120826013258334433132667962066690382749133395584248692855186538737263243628351784470370735287640284516249435001460199838305611167617396832527957625115057009 : Int) * 1) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (1381120826013258334433132667962066690382749133395584248692855186538737263243628351784470370735287640284516249435001460199838305611167617396832527957625115057009 : Int) * 1 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G033082P01AtanSeries.hi) = N3.frac (1381120826013258334433132667962066690382749133395584248692855186538737263243628351784470370735287640284516249435001460199838305611167617396832527957625115057009) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G033082P01AtanShifted.lo = N3.frac (1381120826000295263510969435393916395632061048371186770314798074121989390973948794392530652655451457033124559393890804304383475775669736153098875491655923721359) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_36239efe83b8bbf5
  have hBridge17 : q11EdgeS002G033082P01AtanShifted.hi = N3.frac (1381120826013258334433132667962066690382749133395584248692855186538737263243628351784470370735287640284516249435001460199838305611167617396832527957625115057009) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8fb5399b7365f9ad
  have hInt18 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt19 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt20 : (1381120826000295263510969435393916395632061048371186770314798074121989390973948794392530652655451457033124559393890804304383475775669736153098875491655923721359 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (1381120826000295263510969435393916395632061048371186770314798074121989390973948794392530652655451457033124559393890804304383475775669736153098875491655923721359 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G033082P01AtanSeries.lo) = q11EdgeS002G033082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt23 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt24 : (1381120826013258334433132667962066690382749133395584248692855186538737263243628351784470370735287640284516249435001460199838305611167617396832527957625115057009 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (1381120826013258334433132667962066690382749133395584248692855186538737263243628351784470370735287640284516249435001460199838305611167617396832527957625115057009 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G033082P01AtanSeries.hi) = q11EdgeS002G033082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G033082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_05f897b3020af91f : q11EdgeS002G033082P01AtanPositive.lo = N3.frac (394773083143192809034987182914982096809945763597771751209633541727594119253997569225013111849811565662029019531233062745952231210493948893756579729476590886679370935493031187) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G033082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6f2b06b521cc5ca8 : q11EdgeS002G033082P01AtanPositive.hi = N3.frac (394773083143440059992332031521353736284963602923771835923375854279130011004301893891138442134309202210738820143918882312717728433840051923539612887170764517902691450451036909) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G033082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082P01AtanPositive_exact : atanP q11EdgeS002G033082P01AtanMagnitude = q11EdgeS002G033082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G033082P01AtanMagnitude q11EdgeS002G033082P01AtanReduced q11EdgeS002G033082P01AtanShifted q11EdgeS002G033082P01AtanPositive
    q11EdgeS002G033082P01AtanReduced_exact q11EdgeS002G033082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G033082P01AtanMagnitude = N3.frac (5524225735805093) (544568261718750) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (544568261718750 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 544568261718749 rfl
  have hInt7 : (1 : Int) * 544568261718750 < (5524225735805093 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4979657474086342 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G033082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G033082P01AtanShifted.lo = N3.frac (1381120826000295263510969435393916395632061048371186770314798074121989390973948794392530652655451457033124559393890804304383475775669736153098875491655923721359) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_36239efe83b8bbf5
  have hBridge24 : q11EdgeS002G033082P01AtanShifted.hi = N3.frac (1381120826013258334433132667962066690382749133395584248692855186538737263243628351784470370735287640284516249435001460199838305611167617396832527957625115057009) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8fb5399b7365f9ad
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt33 : ((157079632679489661923 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) - (1381120826013258334433132667962066690382749133395584248692855186538737263243628351784470370735287640284516249435001460199838305611167617396832527957625115057009 : Int) * 100000000000000000000) * (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) = (394773083143192809034987182914982096809945763597771751209633541727594119253997569225013111849811565662029019531233062745952231210493948893756579729476590886679370935493031187 : Int) * 100000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G033082P01AtanShifted.hi) = N3.frac (394773083143192809034987182914982096809945763597771751209633541727594119253997569225013111849811565662029019531233062745952231210493948893756579729476590886679370935493031187) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt42 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt43 : ((314159265358979323847 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) - (1381120826000295263510969435393916395632061048371186770314798074121989390973948794392530652655451457033124559393890804304383475775669736153098875491655923721359 : Int) * 200000000000000000000) * (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) = (394773083143440059992332031521353736284963602923771835923375854279130011004301893891138442134309202210738820143918882312717728433840051923539612887170764517902691450451036909 : Int) * 200000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G033082P01AtanShifted.lo) = N3.frac (394773083143440059992332031521353736284963602923771835923375854279130011004301893891138442134309202210738820143918882312717728433840051923539612887170764517902691450451036909) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G033082P01AtanPositive.lo = N3.frac (394773083143192809034987182914982096809945763597771751209633541727594119253997569225013111849811565662029019531233062745952231210493948893756579729476590886679370935493031187) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_05f897b3020af91f
  have hBridge46 : q11EdgeS002G033082P01AtanPositive.hi = N3.frac (394773083143440059992332031521353736284963602923771835923375854279130011004301893891138442134309202210738820143918882312717728433840051923539612887170764517902691450451036909) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6f2b06b521cc5ca8
  have hInt47 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt48 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt49 : (394773083143192809034987182914982096809945763597771751209633541727594119253997569225013111849811565662029019531233062745952231210493948893756579729476590886679370935493031187 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) = (394773083143192809034987182914982096809945763597771751209633541727594119253997569225013111849811565662029019531233062745952231210493948893756579729476590886679370935493031187 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G033082P01AtanShifted.hi) = q11EdgeS002G033082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt52 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt53 : (394773083143440059992332031521353736284963602923771835923375854279130011004301893891138442134309202210738820143918882312717728433840051923539612887170764517902691450451036909 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) = (394773083143440059992332031521353736284963602923771835923375854279130011004301893891138442134309202210738820143918882312717728433840051923539612887170764517902691450451036909 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G033082P01AtanShifted.lo) = q11EdgeS002G033082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G033082P01AtanValue_exact : atanI q11EdgeS002G033082P01AtanArgument = q11EdgeS002G033082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G033082P01AtanArgument q11EdgeS002G033082P01AtanMagnitude q11EdgeS002G033082P01AtanPositive q11EdgeS002G033082P01AtanValue
    q11EdgeS002G033082P01AtanMagnitude_exact q11EdgeS002G033082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G033082P01AtanArgument = N3.frac (5524225735805093) (544568261718750) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (544568261718750 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 544568261718749 rfl
  have hInt7 : (0 : Int) * 544568261718750 ≤ (5524225735805093 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5524225735805093 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G033082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G033082P01AtanPositive.lo = N3.frac (394773083143192809034987182914982096809945763597771751209633541727594119253997569225013111849811565662029019531233062745952231210493948893756579729476590886679370935493031187) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_05f897b3020af91f
  have hBridge10 : q11EdgeS002G033082P01AtanPositive.hi = N3.frac (394773083143440059992332031521353736284963602923771835923375854279130011004301893891138442134309202210738820143918882312717728433840051923539612887170764517902691450451036909) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6f2b06b521cc5ca8
  have hInt11 : 0 < ((78105926513671875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt12 : (1619070001928 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) ≤ (394773083143192809034987182914982096809945763597771751209633541727594119253997569225013111849811565662029019531233062745952231210493948893756579729476590886679370935493031187 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 30574527333920317027993972120580577185643951023446127991914065941840307314086973791370336845293141700999797668570575591026610559371555946458090441285889483646613522703450112 rfl
  have hInt13 : (394773083143192809034987182914982096809945763597771751209633541727594119253997569225013111849811565662029019531233062745952231210493948893756579729476590886679370935493031187 : Int) * 1099511627776 < ((1619070001928 : Int)+1) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 237516163452773702126086264049599793380899032547480878266767497105233050611455872253569483716198408769657821761476594224628282751736457744609515968284004916353386477296549887 rfl
  have hBridge14 : (rdn q11EdgeS002G033082P01AtanPositive.lo) = N3.frac (1619070001928) 1099511627776 := root129_rdn_cert (1619070001928 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((78105926513671875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt16 : ((1619070001930 : Int)-1) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) < (394773083143440059992332031521353736284963602923771835923375854279130011004301893891138442134309202210738820143918882312717728433840051923539612887170764517902691450451036909 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 34339139126635132033880140329082810587880830173224191879016730159604706412393755680056056380545175528929765365486369090653688951211737578292632089245872656898041201645584383 rfl
  have hInt17 : (394773083143440059992332031521353736284963602923771835923375854279130011004301893891138442134309202210738820143918882312717728433840051923539612887170764517902691450451036909 : Int) * 1099511627776 ≤ (1619070001930 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 233751551660058887120200095841097559978662153397702814379664832887468651513149090364883764180946374941727854064560800725001204359896276112774974320324021743101958798354415616 rfl
  have hBridge18 : (rup q11EdgeS002G033082P01AtanPositive.hi) = N3.frac (1619070001930) 1099511627776 := root129_rup_cert (1619070001930 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G033082P01AtanValue.lo = N3.frac (202383750241) (137438953472) := rfl
  have hBridge20 : q11EdgeS002G033082P01AtanValue.hi = N3.frac (809535000965) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1619070001928 : Int) * 137438953472 = (202383750241 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G033082P01AtanPositive.lo) = q11EdgeS002G033082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1619070001930 : Int) * 549755813888 = (809535000965 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G033082P01AtanPositive.hi) = q11EdgeS002G033082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G033082P01 : EV := ⟨⟨((-333700013469 : Rat) / 1099511627776), ((-166850006733 : Rat) / 549755813888)⟩, ⟨((1548115704791 : Rat) / 2199023255552), ((1548115704793 : Rat) / 2199023255552)⟩, ⟨((202383750241 : Rat) / 137438953472), ((809535000965 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G033082P01AtU_exact : edge q11EdgeS002G033082P01U q11EdgeS002G033082Y = q11EdgeS002G033082P01 := by
  refine q11Edge082_exact q11EdgeS002G033082P01U q11EdgeS002G033082Y q11EdgeS002G033082P01LogArgument q11EdgeS002G033082P01AtanArgument q11EdgeS002G033082P01LogValue q11EdgeS002G033082P01AtanValue q11EdgeS002G033082P01
    q11EdgeS002G033082P01LogArgument_exact q11EdgeS002G033082P01AtanArgument_exact q11EdgeS002G033082P01LogValue_exact q11EdgeS002G033082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G033082P01U = N3.frac (38669580150635651) (19218764272370000) := rfl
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
  have hInt18 : (0 : Int) * 19218764272370000 ≤ (38669580150635651 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38669580150635651 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G033082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15375011417896 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15375011417895 rfl
  have hInt22 : (0 : Int) * 15375011417896 ≤ (3049582265625 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3049582265625 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G033082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G033082P01LogValue.lo = N3.frac (1548115704791) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G033082P01LogValue.hi = N3.frac (1548115704793) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1548115704791 : Int) * (2199023255552 : Int) = (1548115704791 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082P01LogValue.lo) = N3.frac (1548115704791) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1548115704793 : Int) * (2199023255552 : Int) = (1548115704793 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082P01LogValue.hi) = N3.frac (1548115704793) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G033082P01AtanValue.lo = N3.frac (202383750241) (137438953472) := rfl
  have hBridge37 : q11EdgeS002G033082P01AtanValue.hi = N3.frac (809535000965) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1548115704791 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-650907550761 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082P01LogValue.lo) - (1 : Rat)) = N3.frac (-650907550761) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (3250962275224118603284480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (38669580150635651 : Int) * (-650907550761 : Int) * (3250962275224118603284480000 : Int) = (-1936178592677417925361444647 : Int) * 19218764272370000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G033082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082P01LogValue.lo) - (1 : Rat))) = N3.frac (-1936178592677417925361444647) (3250962275224118603284480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15375011417896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2113125478895677092134912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (3049582265625 : Int) * (202383750241 : Int) * (2113125478895677092134912 : Int) = (617185895585632919765625 : Int) * 15375011417896 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS002G033082Y * q11EdgeS002G033082P01AtanValue.lo) = N3.frac (617185895585632919765625) (2113125478895677092134912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (3250962275224118603284480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2113125478895677092134912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (42262509577913541842698240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1936178592677417925361444647 : Int) * 2113125478895677092134912 + (617185895585632919765625 : Int) * 3250962275224118603284480000) * (42262509577913541842698240000 : Int) = (-12826603793093774634386280411 : Int) * 3250962275224118603284480000 * 2113125478895677092134912 := rfl
  have hBridge57 : ((q11EdgeS002G033082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G033082Y * q11EdgeS002G033082P01AtanValue.lo)) = N3.frac (-12826603793093774634386280411) (42262509577913541842698240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1548115704793 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-650907550759 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082P01LogValue.hi) - (1 : Rat)) = N3.frac (-650907550759) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (42262509577913541842698240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (38669580150635651 : Int) * (-650907550759 : Int) * (42262509577913541842698240000 : Int) = (-25170321704729093869397509109 : Int) * 19218764272370000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G033082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082P01LogValue.hi) - (1 : Rat))) = N3.frac (-25170321704729093869397509109) (42262509577913541842698240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15375011417896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8452501915582708368539648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (3049582265625 : Int) * (809535000965 : Int) * (8452501915582708368539648 : Int) = (2468743582345581261328125 : Int) * 15375011417896 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G033082Y * q11EdgeS002G033082P01AtanValue.hi) = N3.frac (2468743582345581261328125) (8452501915582708368539648) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (42262509577913541842698240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8452501915582708368539648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (42262509577913541842698240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-25170321704729093869397509109 : Int) * 8452501915582708368539648 + (2468743582345581261328125 : Int) * 42262509577913541842698240000) * (42262509577913541842698240000 : Int) = (-12826603793001187562756884109 : Int) * 42262509577913541842698240000 * 8452501915582708368539648 := rfl
  have hBridge77 : ((q11EdgeS002G033082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G033082Y * q11EdgeS002G033082P01AtanValue.hi)) = N3.frac (-12826603793001187562756884109) (42262509577913541842698240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (42262509577913541842698240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-333700013469 : Int) * 42262509577913541842698240000 ≤ (-12826603793093774634386280411 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1138362559739329842002264064 rfl
  have hInt80 : (-12826603793093774634386280411 : Int) * 1099511627776 < ((-333700013469 : Int)+1) * 42262509577913541842698240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41124147018174212000695975935 rfl
  have hBridge81 : (rdn ((q11EdgeS002G033082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G033082Y * q11EdgeS002G033082P01AtanValue.lo))) = N3.frac (-333700013469) 1099511627776 := root129_rdn_cert (-333700013469 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (42262509577913541842698240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-333700013466 : Int)-1) * 42262509577913541842698240000 < (-12826603793001187562756884109 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18413905242162882780820668415 rfl
  have hInt84 : (-12826603793001187562756884109 : Int) * 1099511627776 ≤ (-333700013466 : Int) * 42262509577913541842698240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23848604335750659061877571584 rfl
  have hBridge85 : (rup ((q11EdgeS002G033082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G033082Y * q11EdgeS002G033082P01AtanValue.hi))) = N3.frac (-333700013466) 1099511627776 := root129_rup_cert (-333700013466 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G033082P01.g.lo = N3.frac (-333700013469) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-333700013469 : Int) * 1099511627776 = (-333700013469 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G033082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G033082Y * q11EdgeS002G033082P01AtanValue.lo))) = q11EdgeS002G033082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G033082P01.g.hi = N3.frac (-166850006733) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-333700013466 : Int) * 549755813888 = (-166850006733 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G033082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G033082Y * q11EdgeS002G033082P01AtanValue.hi))) = q11EdgeS002G033082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G033082P01.l.lo = N3.frac (1548115704791) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1548115704791 : Int) * 2199023255552 = (1548115704791 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082P01LogValue.lo) = q11EdgeS002G033082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G033082P01.l.hi = N3.frac (1548115704793) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1548115704793 : Int) * 2199023255552 = (1548115704793 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082P01LogValue.hi) = q11EdgeS002G033082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G033082P01.a.lo = N3.frac (202383750241) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (202383750241 : Int) * 137438953472 = (202383750241 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS002G033082P01AtanValue.lo = q11EdgeS002G033082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G033082P01.a.hi = N3.frac (809535000965) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (809535000965 : Int) * 549755813888 = (809535000965 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G033082P01AtanValue.hi = q11EdgeS002G033082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G033082P01_exact : edge (q11EdgeS002G033082X - pinnedEdge 1) q11EdgeS002G033082Y = q11EdgeS002G033082P01 := by
  rw [q11EdgeS002G033082P01U_exact]
  exact q11EdgeS002G033082P01AtU_exact

end Li2Lean.P0.Q11Data
end
