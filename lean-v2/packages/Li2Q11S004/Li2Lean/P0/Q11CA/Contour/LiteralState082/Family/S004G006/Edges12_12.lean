/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G006.Coordinates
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
def q11EdgeS004G006082F03U : Rat := ((7743265606749787001661 : Rat) / 1357548392963695445000)
def q11EdgeS004G006082F03LogArgument : Rat := ((60663155416100291144042777890991792416758921 : Rat) / 1842937639238312068403657790713748025000000)
def q11EdgeS004G006082F03AtanArgument : Rat := ((2581088535583262333887 : Rat) / 279879569225000000000)
theorem q11EdgeS004G006082F03U_exact : q11EdgeS004G006082X + frequencyEdge 3 = q11EdgeS004G006082F03U := by
  have hBridge1 : q11EdgeS004G006082X = N3.frac (2991846231376852944161) (1357548392963695445000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1357548392963695445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1357548392963695445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((2991846231376852944161 : Int) * 2 + (7 : Int) * 1357548392963695445000) * (1357548392963695445000 : Int) = (7743265606749787001661 : Int) * 1357548392963695445000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G006082X + frequencyEdge 3) = N3.frac (7743265606749787001661) (1357548392963695445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G006082F03U = N3.frac (7743265606749787001661) (1357548392963695445000) := rfl
  have hInt9 : (1357548392963695445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1357548392963695445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7743265606749787001661 : Int) * 1357548392963695445000 = (7743265606749787001661 : Int) * 1357548392963695445000 := rfl
  have hBridge12 : (q11EdgeS004G006082X + frequencyEdge 3) = q11EdgeS004G006082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G006082F03LogArgument_exact : q11EdgeS004G006082F03U ^ 2 + q11EdgeS004G006082Y ^ 2 = q11EdgeS004G006082F03LogArgument := by
  have hBridge1 : q11EdgeS004G006082F03U = N3.frac (7743265606749787001661) (1357548392963695445000) := rfl
  have hInt2 : (1357548392963695445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1357548392963695445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1842937639238312068403657790713748025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7743265606749787001661 : Int) * (7743265606749787001661 : Int) * (1842937639238312068403657790713748025000000 : Int) = (59958162256674147040137152890991792416758921 : Int) * 1357548392963695445000 * 1357548392963695445000 := rfl
  have hBridge6 : (q11EdgeS004G006082F03U * q11EdgeS004G006082F03U) = N3.frac (59958162256674147040137152890991792416758921) (1842937639238312068403657790713748025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082F03U ^ 2) = (q11EdgeS004G006082F03U * q11EdgeS004G006082F03U) := pow_two q11EdgeS004G006082F03U
  have hBridge8 : (q11EdgeS004G006082F03U ^ 2) = N3.frac (59958162256674147040137152890991792416758921) (1842937639238312068403657790713748025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082Y = N3.frac (167927741535000000) (271509678592739089) := rfl
  have hInt10 : (271509678592739089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (271509678592739089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (73717505569532482736146311628549921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (167927741535000000 : Int) * (167927741535000000 : Int) * (73717505569532482736146311628549921 : Int) = (28199726377045764156225000000000000 : Int) * 271509678592739089 * 271509678592739089 := rfl
  have hBridge14 : (q11EdgeS004G006082Y * q11EdgeS004G006082Y) = N3.frac (28199726377045764156225000000000000) (73717505569532482736146311628549921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G006082Y ^ 2) = (q11EdgeS004G006082Y * q11EdgeS004G006082Y) := pow_two q11EdgeS004G006082Y
  have hBridge16 : (q11EdgeS004G006082Y ^ 2) = N3.frac (28199726377045764156225000000000000) (73717505569532482736146311628549921) := hBridge15.trans hBridge14
  have hInt17 : (1842937639238312068403657790713748025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (73717505569532482736146311628549921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1842937639238312068403657790713748025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((59958162256674147040137152890991792416758921 : Int) * 73717505569532482736146311628549921 + (28199726377045764156225000000000000 : Int) * 1842937639238312068403657790713748025000000) * (1842937639238312068403657790713748025000000 : Int) = (60663155416100291144042777890991792416758921 : Int) * 1842937639238312068403657790713748025000000 * 73717505569532482736146311628549921 := rfl
  have hBridge21 : ((q11EdgeS004G006082F03U ^ 2) + (q11EdgeS004G006082Y ^ 2)) = N3.frac (60663155416100291144042777890991792416758921) (1842937639238312068403657790713748025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G006082F03LogArgument = N3.frac (60663155416100291144042777890991792416758921) (1842937639238312068403657790713748025000000) := rfl
  have hInt23 : (1842937639238312068403657790713748025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1842937639238312068403657790713748025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (60663155416100291144042777890991792416758921 : Int) * 1842937639238312068403657790713748025000000 = (60663155416100291144042777890991792416758921 : Int) * 1842937639238312068403657790713748025000000 := rfl
  have hBridge26 : ((q11EdgeS004G006082F03U ^ 2) + (q11EdgeS004G006082Y ^ 2)) = q11EdgeS004G006082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G006082F03AtanArgument_exact : q11EdgeS004G006082F03U / q11EdgeS004G006082Y = q11EdgeS004G006082F03AtanArgument := by
  have hBridge1 : q11EdgeS004G006082F03U = N3.frac (7743265606749787001661) (1357548392963695445000) := rfl
  have hBridge2 : q11EdgeS004G006082Y = N3.frac (167927741535000000) (271509678592739089) := rfl
  have hInt3 : (1357548392963695445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (271509678592739089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (279879569225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (167927741535000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7743265606749787001661 : Int) * 271509678592739089 * (279879569225000000000 : Int) = (2581088535583262333887 : Int) * 1357548392963695445000 * (167927741535000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G006082F03U / q11EdgeS004G006082Y) = N3.frac (2581088535583262333887) (279879569225000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G006082F03AtanArgument = N3.frac (2581088535583262333887) (279879569225000000000) := rfl
  have hInt10 : (279879569225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (279879569225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2581088535583262333887 : Int) * 279879569225000000000 = (2581088535583262333887 : Int) * 279879569225000000000 := rfl
  have hBridge13 : (q11EdgeS004G006082F03U / q11EdgeS004G006082Y) = q11EdgeS004G006082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G006082F03LogK : Int := 5
def q11EdgeS004G006082F03LogDown : Rat := ((141375520819 : Rat) / 137438953472)
def q11EdgeS004G006082F03LogUp : Rat := ((1131004166553 : Rat) / 1099511627776)
def q11EdgeS004G006082F03LogY : Rat := ((3936567347 : Rat) / 278814474291)
theorem q11EdgeS004G006082F03LogK_exact : logRed q11EdgeS004G006082F03LogArgument = q11EdgeS004G006082F03LogK := by
  have hBridge1 : q11EdgeS004G006082F03LogArgument = N3.frac (60663155416100291144042777890991792416758921) (1842937639238312068403657790713748025000000) := rfl
  have hInt2 : (1842937639238312068403657790713748025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-381278569648459868959435794587563699720519 : Int) * 60663155416100291144042777890991792416758921 + (12550376439743457977676306892932762577331980 : Int) * 1842937639238312068403657790713748025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G006082F03LogArgument.num = (60663155416100291144042777890991792416758921 : Int) ∧ q11EdgeS004G006082F03LogArgument.den = (1842937639238312068403657790713748025000000 : Nat) := N3.canonical hInt2 (-381278569648459868959435794587563699720519) (12550376439743457977676306892932762577331980) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 60663155416100291144042777890991792416758921 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (60663155416100291144042777890991792416758921 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 60663155416100291144042777890991792416758921 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1842937639238312068403657790713748025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1842937639238312068403657790713748025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1842937639238312068403657790713748025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (1842937639238312068403657790713748025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (58974004455625986188917049302839936800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (60663155416100291144042777890991792416758921 : Int) * 1 * (58974004455625986188917049302839936800000000 : Int) = (60663155416100291144042777890991792416758921 : Int) * 1842937639238312068403657790713748025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS004G006082F03LogArgument / pow2z (5 : Int)) = N3.frac (60663155416100291144042777890991792416758921) (58974004455625986188917049302839936800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (58974004455625986188917049302839936800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 58974004455625986188917049302839936799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (60663155416100291144042777890991792416758921 : Int) * 3 ≤ (4 : Int) * 58974004455625986188917049302839936800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 53906551574203071323539863538384369949723237 rfl
  have hBridge42 : (q11EdgeS004G006082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (58974004455625986188917049302839936800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 58974004455625986188917049302839936799999999 rfl
  have hInt45 : (2 : Int) * 58974004455625986188917049302839936800000000 ≤ (60663155416100291144042777890991792416758921 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 64041457337048901054294235067295503650276763 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G006082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 140 = 5 := rfl
  have he : (Nat.log2 q11EdgeS004G006082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G006082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 60663155416100291144042777890991792416758921 : Int) - (Nat.log2 1842937639238312068403657790713748025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G006082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS004G006082F03LogDown_exact : rdn (q11EdgeS004G006082F03LogArgument / pow2z q11EdgeS004G006082F03LogK) = q11EdgeS004G006082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G006082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G006082F03LogK]
  have hBridge8 : pow2z q11EdgeS004G006082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082F03LogArgument = N3.frac (60663155416100291144042777890991792416758921) (1842937639238312068403657790713748025000000) := rfl
  have hInt10 : (1842937639238312068403657790713748025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (58974004455625986188917049302839936800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (60663155416100291144042777890991792416758921 : Int) * 1 * (58974004455625986188917049302839936800000000 : Int) = (60663155416100291144042777890991792416758921 : Int) * 1842937639238312068403657790713748025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G006082F03LogArgument / pow2z q11EdgeS004G006082F03LogK) = N3.frac (60663155416100291144042777890991792416758921) (58974004455625986188917049302839936800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (58974004455625986188917049302839936800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1131004166552 : Int) * 58974004455625986188917049302839936800000000 ≤ (60663155416100291144042777890991792416758921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15698736824801838079634600062140297279389696 rfl
  have hInt18 : (60663155416100291144042777890991792416758921 : Int) * 1099511627776 < ((1131004166552 : Int)+1) * 58974004455625986188917049302839936800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43275267630824148109282449240699639520610303 rfl
  have hBridge19 : (rdn (q11EdgeS004G006082F03LogArgument / pow2z q11EdgeS004G006082F03LogK)) = N3.frac (1131004166552) 1099511627776 := root129_rdn_cert (1131004166552 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G006082F03LogDown = N3.frac (141375520819) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1131004166552 : Int) * 137438953472 = (141375520819 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G006082F03LogArgument / pow2z q11EdgeS004G006082F03LogK)) = q11EdgeS004G006082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G006082F03LogUp_exact : rup (q11EdgeS004G006082F03LogArgument / pow2z q11EdgeS004G006082F03LogK) = q11EdgeS004G006082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G006082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G006082F03LogK]
  have hBridge8 : pow2z q11EdgeS004G006082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082F03LogArgument = N3.frac (60663155416100291144042777890991792416758921) (1842937639238312068403657790713748025000000) := rfl
  have hInt10 : (1842937639238312068403657790713748025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (58974004455625986188917049302839936800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (60663155416100291144042777890991792416758921 : Int) * 1 * (58974004455625986188917049302839936800000000 : Int) = (60663155416100291144042777890991792416758921 : Int) * 1842937639238312068403657790713748025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G006082F03LogArgument / pow2z q11EdgeS004G006082F03LogK) = N3.frac (60663155416100291144042777890991792416758921) (58974004455625986188917049302839936800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (58974004455625986188917049302839936800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1131004166553 : Int)-1) * 58974004455625986188917049302839936800000000 < (60663155416100291144042777890991792416758921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15698736824801838079634600062140297279389695 rfl
  have hInt18 : (60663155416100291144042777890991792416758921 : Int) * 1099511627776 ≤ (1131004166553 : Int) * 58974004455625986188917049302839936800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43275267630824148109282449240699639520610304 rfl
  have hBridge19 : (rup (q11EdgeS004G006082F03LogArgument / pow2z q11EdgeS004G006082F03LogK)) = N3.frac (1131004166553) 1099511627776 := root129_rup_cert (1131004166553 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G006082F03LogUp = N3.frac (1131004166553) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1131004166553 : Int) * 1099511627776 = (1131004166553 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G006082F03LogArgument / pow2z q11EdgeS004G006082F03LogK)) = q11EdgeS004G006082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G006082F03LogY_exact : logCoordinate q11EdgeS004G006082F03LogDown = q11EdgeS004G006082F03LogY := by
  have hBridge1 : q11EdgeS004G006082F03LogDown = N3.frac (141375520819) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((141375520819 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (3936567347 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS004G006082F03LogDown - (1 : Rat)) = N3.frac (3936567347) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((141375520819 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (278814474291 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS004G006082F03LogDown + (1 : Rat)) = N3.frac (278814474291) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (278814474291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (278814474291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3936567347 : Int) * 137438953472 * (278814474291 : Int) = (3936567347 : Int) * 137438953472 * (278814474291 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G006082F03LogDown - (1 : Rat)) / (q11EdgeS004G006082F03LogDown + (1 : Rat))) = N3.frac (3936567347) (278814474291) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G006082F03LogDown = ((q11EdgeS004G006082F03LogDown - (1 : Rat)) / (q11EdgeS004G006082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G006082F03LogDown = N3.frac (3936567347) (278814474291) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G006082F03LogY = N3.frac (3936567347) (278814474291) := rfl
  have hInt23 : (278814474291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (278814474291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3936567347 : Int) * 278814474291 = (3936567347 : Int) * 278814474291 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G006082F03LogDown = q11EdgeS004G006082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G006082F03LogH0 : Rat := ((40483586879933935921475453898963914416883954252087131742496259703541213016981901788283110286658029881111955125389316 : Rat) / 40480896673804808565558999014553942863342423767147820370359342095577536775255234599066361444634643289832896774827755)
def q11EdgeS004G006082F03LogH1 : Rat := ((173600186043785849464879942906678590690610729039617909791673042447305698050149445771698345329 : Rat) / 520738265406817178405056284471531857956920182876999036277857208538942055198319973540744346355)
def q11EdgeS004G006082F03LogH2 : Rat := ((1339925647616993711723891580718407994709029559364194766533433183978016 : Rat) / 6698674272064082596986359102820052763106779968782760423916667107456955)
def q11EdgeS004G006082F03LogH3 : Rat := ((2462393894834711025984717468807496681517341925 : Rat) / 17234084753943579779554096845210441195118879911)
def q11EdgeS004G006082F03LogH4 : Rat := ((10558667788618899988212 : Rat) / 95012513535092633275499)
def q11EdgeS004G006082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G006082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G006082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G006082F03LogP1 : Rat := ((15496562477466618409 : Rat) / 77737511074166699952681)
def q11EdgeS004G006082F03LogP2 : Rat := ((240143448618026338185191410925617691281 : Rat) / 6043120628006190312311176815853011847639087761)
def q11EdgeS004G006082F03LogP3 : Rat := ((3721397955063539812044266194256684916279091607484793391929 : Rat) / 469777156742156441866575833184782921049046906901648133625324706237241)
def q11EdgeS004G006082F03LogP4 : Rat := ((57668875914158655995168410609921990909158996717442909551314302832368623420961 : Rat) / 36519306924633931992042908261639896532043753084880451894810765274159572702219842300259993121)
def q11EdgeS004G006082F03LogP5 : Rat := ((893669338609029460647361017787489603665868943170636198118931564308663614583991648642605959071049 : Rat) / 2838920026474622938363877852968718070935702446007769220778447367741801280342574893960498075338013945001268085507401)
def q11EdgeS004G006082F03LogP6 : Rat := ((13848802739951095878209270477279540660364725409304334649852566541080613655095064747989746868795915512664025002341041 : Rat) / 220690576996744621685114836947811640432597635616296058089443894236816562821525501612187407300437458964544543238886593672797753208575292081)
theorem q11EdgeS004G006082F03LogH6_exact : hsum (q11EdgeS004G006082F03LogY ^ 2) 6 0 = q11EdgeS004G006082F03LogH6 := by
  have hBridge1 : q11EdgeS004G006082F03LogY = N3.frac (3936567347) (278814474291) := rfl
  have hInt2 : (278814474291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (278814474291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (77737511074166699952681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3936567347 : Int) * (3936567347 : Int) * (77737511074166699952681 : Int) = (15496562477466618409 : Int) * 278814474291 * 278814474291 := rfl
  have hBridge6 : (q11EdgeS004G006082F03LogY * q11EdgeS004G006082F03LogY) = N3.frac (15496562477466618409) (77737511074166699952681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082F03LogY ^ 2) = (q11EdgeS004G006082F03LogY * q11EdgeS004G006082F03LogY) := pow_two q11EdgeS004G006082F03LogY
  have hBridge8 : (q11EdgeS004G006082F03LogY ^ 2) = N3.frac (15496562477466618409) (77737511074166699952681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G006082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G006082F03LogH5_exact : hsum (q11EdgeS004G006082F03LogY ^ 2) 5 1 = q11EdgeS004G006082F03LogH5 := by
  have hBridge1 : q11EdgeS004G006082F03LogY = N3.frac (3936567347) (278814474291) := rfl
  have hInt2 : (278814474291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (278814474291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (77737511074166699952681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3936567347 : Int) * (3936567347 : Int) * (77737511074166699952681 : Int) = (15496562477466618409 : Int) * 278814474291 * 278814474291 := rfl
  have hBridge6 : (q11EdgeS004G006082F03LogY * q11EdgeS004G006082F03LogY) = N3.frac (15496562477466618409) (77737511074166699952681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082F03LogY ^ 2) = (q11EdgeS004G006082F03LogY * q11EdgeS004G006082F03LogY) := pow_two q11EdgeS004G006082F03LogY
  have hBridge8 : (q11EdgeS004G006082F03LogY ^ 2) = N3.frac (15496562477466618409) (77737511074166699952681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G006082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (77737511074166699952681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (15496562477466618409 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 77737511074166699952681 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G006082F03LogY ^ 2) * q11EdgeS004G006082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G006082F03LogY ^ 2) * q11EdgeS004G006082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G006082F03LogY ^ 2) * q11EdgeS004G006082F03LogH6)) = q11EdgeS004G006082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G006082F03LogY ^ 2) 5 0 q11EdgeS004G006082F03LogH6 q11EdgeS004G006082F03LogH5 q11EdgeS004G006082F03LogH6_exact hBridge32
theorem q11EdgeS004G006082F03LogH4_exact : hsum (q11EdgeS004G006082F03LogY ^ 2) 4 2 = q11EdgeS004G006082F03LogH4 := by
  have hBridge1 : q11EdgeS004G006082F03LogY = N3.frac (3936567347) (278814474291) := rfl
  have hInt2 : (278814474291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (278814474291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (77737511074166699952681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3936567347 : Int) * (3936567347 : Int) * (77737511074166699952681 : Int) = (15496562477466618409 : Int) * 278814474291 * 278814474291 := rfl
  have hBridge6 : (q11EdgeS004G006082F03LogY * q11EdgeS004G006082F03LogY) = N3.frac (15496562477466618409) (77737511074166699952681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082F03LogY ^ 2) = (q11EdgeS004G006082F03LogY * q11EdgeS004G006082F03LogY) := pow_two q11EdgeS004G006082F03LogY
  have hBridge8 : (q11EdgeS004G006082F03LogY ^ 2) = N3.frac (15496562477466618409) (77737511074166699952681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082F03LogH4 = N3.frac (10558667788618899988212) (95012513535092633275499) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G006082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (77737511074166699952681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (855112621815833699479491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (15496562477466618409 : Int) * (1 : Int) * (855112621815833699479491 : Int) = (15496562477466618409 : Int) * 77737511074166699952681 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G006082F03LogY ^ 2) * q11EdgeS004G006082F03LogH5) = N3.frac (15496562477466618409) (855112621815833699479491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (855112621815833699479491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (95012513535092633275499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 855112621815833699479491 + (15496562477466618409 : Int) * 9) * (95012513535092633275499 : Int) = (10558667788618899988212 : Int) * 9 * 855112621815833699479491 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G006082F03LogY ^ 2) * q11EdgeS004G006082F03LogH5)) = N3.frac (10558667788618899988212) (95012513535092633275499) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (95012513535092633275499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (95012513535092633275499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10558667788618899988212 : Int) * 95012513535092633275499 = (10558667788618899988212 : Int) * 95012513535092633275499 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G006082F03LogY ^ 2) * q11EdgeS004G006082F03LogH5)) = q11EdgeS004G006082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G006082F03LogY ^ 2) 4 1 q11EdgeS004G006082F03LogH5 q11EdgeS004G006082F03LogH4 q11EdgeS004G006082F03LogH5_exact hBridge32
theorem q11EdgeS004G006082F03LogH3_exact : hsum (q11EdgeS004G006082F03LogY ^ 2) 3 3 = q11EdgeS004G006082F03LogH3 := by
  have hBridge1 : q11EdgeS004G006082F03LogY = N3.frac (3936567347) (278814474291) := rfl
  have hInt2 : (278814474291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (278814474291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (77737511074166699952681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3936567347 : Int) * (3936567347 : Int) * (77737511074166699952681 : Int) = (15496562477466618409 : Int) * 278814474291 * 278814474291 := rfl
  have hBridge6 : (q11EdgeS004G006082F03LogY * q11EdgeS004G006082F03LogY) = N3.frac (15496562477466618409) (77737511074166699952681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082F03LogY ^ 2) = (q11EdgeS004G006082F03LogY * q11EdgeS004G006082F03LogY) := pow_two q11EdgeS004G006082F03LogY
  have hBridge8 : (q11EdgeS004G006082F03LogY ^ 2) = N3.frac (15496562477466618409) (77737511074166699952681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082F03LogH3 = N3.frac (2462393894834711025984717468807496681517341925) (17234084753943579779554096845210441195118879911) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G006082F03LogH4 = N3.frac (10558667788618899988212) (95012513535092633275499) := rfl
  have hInt19 : (77737511074166699952681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (95012513535092633275499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2462012107706225682793442406458634456445554273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (15496562477466618409 : Int) * (10558667788618899988212 : Int) * (2462012107706225682793442406458634456445554273 : Int) = (54541018355049027325008906980317867398236 : Int) * 77737511074166699952681 * 95012513535092633275499 := rfl
  have hBridge23 : ((q11EdgeS004G006082F03LogY ^ 2) * q11EdgeS004G006082F03LogH4) = N3.frac (54541018355049027325008906980317867398236) (2462012107706225682793442406458634456445554273) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2462012107706225682793442406458634456445554273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17234084753943579779554096845210441195118879911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2462012107706225682793442406458634456445554273 + (54541018355049027325008906980317867398236 : Int) * 7) * (17234084753943579779554096845210441195118879911 : Int) = (2462393894834711025984717468807496681517341925 : Int) * 7 * 2462012107706225682793442406458634456445554273 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G006082F03LogY ^ 2) * q11EdgeS004G006082F03LogH4)) = N3.frac (2462393894834711025984717468807496681517341925) (17234084753943579779554096845210441195118879911) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17234084753943579779554096845210441195118879911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17234084753943579779554096845210441195118879911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2462393894834711025984717468807496681517341925 : Int) * 17234084753943579779554096845210441195118879911 = (2462393894834711025984717468807496681517341925 : Int) * 17234084753943579779554096845210441195118879911 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G006082F03LogY ^ 2) * q11EdgeS004G006082F03LogH4)) = q11EdgeS004G006082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G006082F03LogY ^ 2) 3 2 q11EdgeS004G006082F03LogH4 q11EdgeS004G006082F03LogH3 q11EdgeS004G006082F03LogH4_exact hBridge32
theorem q11EdgeS004G006082F03LogH2_exact : hsum (q11EdgeS004G006082F03LogY ^ 2) 2 4 = q11EdgeS004G006082F03LogH2 := by
  have hBridge1 : q11EdgeS004G006082F03LogY = N3.frac (3936567347) (278814474291) := rfl
  have hInt2 : (278814474291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (278814474291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (77737511074166699952681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3936567347 : Int) * (3936567347 : Int) * (77737511074166699952681 : Int) = (15496562477466618409 : Int) * 278814474291 * 278814474291 := rfl
  have hBridge6 : (q11EdgeS004G006082F03LogY * q11EdgeS004G006082F03LogY) = N3.frac (15496562477466618409) (77737511074166699952681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082F03LogY ^ 2) = (q11EdgeS004G006082F03LogY * q11EdgeS004G006082F03LogY) := pow_two q11EdgeS004G006082F03LogY
  have hBridge8 : (q11EdgeS004G006082F03LogY ^ 2) = N3.frac (15496562477466618409) (77737511074166699952681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082F03LogH2 = N3.frac (1339925647616993711723891580718407994709029559364194766533433183978016) (6698674272064082596986359102820052763106779968782760423916667107456955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G006082F03LogH3 = N3.frac (2462393894834711025984717468807496681517341925) (17234084753943579779554096845210441195118879911) := rfl
  have hInt19 : (77737511074166699952681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17234084753943579779554096845210441195118879911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1339734854412816519397271820564010552621355993756552084783333421491391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (15496562477466618409 : Int) * (2462393894834711025984717468807496681517341925 : Int) * (1339734854412816519397271820564010552621355993756552084783333421491391 : Int) = (38158640835438465323952030879488417534713121528536350019952497325 : Int) * 77737511074166699952681 * 17234084753943579779554096845210441195118879911 := rfl
  have hBridge23 : ((q11EdgeS004G006082F03LogY ^ 2) * q11EdgeS004G006082F03LogH3) = N3.frac (38158640835438465323952030879488417534713121528536350019952497325) (1339734854412816519397271820564010552621355993756552084783333421491391) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1339734854412816519397271820564010552621355993756552084783333421491391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6698674272064082596986359102820052763106779968782760423916667107456955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1339734854412816519397271820564010552621355993756552084783333421491391 + (38158640835438465323952030879488417534713121528536350019952497325 : Int) * 5) * (6698674272064082596986359102820052763106779968782760423916667107456955 : Int) = (1339925647616993711723891580718407994709029559364194766533433183978016 : Int) * 5 * 1339734854412816519397271820564010552621355993756552084783333421491391 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G006082F03LogY ^ 2) * q11EdgeS004G006082F03LogH3)) = N3.frac (1339925647616993711723891580718407994709029559364194766533433183978016) (6698674272064082596986359102820052763106779968782760423916667107456955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6698674272064082596986359102820052763106779968782760423916667107456955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6698674272064082596986359102820052763106779968782760423916667107456955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1339925647616993711723891580718407994709029559364194766533433183978016 : Int) * 6698674272064082596986359102820052763106779968782760423916667107456955 = (1339925647616993711723891580718407994709029559364194766533433183978016 : Int) * 6698674272064082596986359102820052763106779968782760423916667107456955 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G006082F03LogY ^ 2) * q11EdgeS004G006082F03LogH3)) = q11EdgeS004G006082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G006082F03LogY ^ 2) 2 3 q11EdgeS004G006082F03LogH3 q11EdgeS004G006082F03LogH2 q11EdgeS004G006082F03LogH3_exact hBridge32
theorem q11EdgeS004G006082F03LogH1_exact : hsum (q11EdgeS004G006082F03LogY ^ 2) 1 5 = q11EdgeS004G006082F03LogH1 := by
  have hBridge1 : q11EdgeS004G006082F03LogY = N3.frac (3936567347) (278814474291) := rfl
  have hInt2 : (278814474291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (278814474291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (77737511074166699952681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3936567347 : Int) * (3936567347 : Int) * (77737511074166699952681 : Int) = (15496562477466618409 : Int) * 278814474291 * 278814474291 := rfl
  have hBridge6 : (q11EdgeS004G006082F03LogY * q11EdgeS004G006082F03LogY) = N3.frac (15496562477466618409) (77737511074166699952681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082F03LogY ^ 2) = (q11EdgeS004G006082F03LogY * q11EdgeS004G006082F03LogY) := pow_two q11EdgeS004G006082F03LogY
  have hBridge8 : (q11EdgeS004G006082F03LogY ^ 2) = N3.frac (15496562477466618409) (77737511074166699952681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082F03LogH1 = N3.frac (173600186043785849464879942906678590690610729039617909791673042447305698050149445771698345329) (520738265406817178405056284471531857956920182876999036277857208538942055198319973540744346355) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G006082F03LogH2 = N3.frac (1339925647616993711723891580718407994709029559364194766533433183978016) (6698674272064082596986359102820052763106779968782760423916667107456955) := rfl
  have hInt19 : (77737511074166699952681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6698674272064082596986359102820052763106779968782760423916667107456955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (520738265406817178405056284471531857956920182876999036277857208538942055198319973540744346355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (15496562477466618409 : Int) * (1339925647616993711723891580718407994709029559364194766533433183978016 : Int) * (520738265406817178405056284471531857956920182876999036277857208538942055198319973540744346355 : Int) = (20764241513456663194514749501304704970668080618231032387306267658346317376121258116896544 : Int) * 77737511074166699952681 * 6698674272064082596986359102820052763106779968782760423916667107456955 := rfl
  have hBridge23 : ((q11EdgeS004G006082F03LogY ^ 2) * q11EdgeS004G006082F03LogH2) = N3.frac (20764241513456663194514749501304704970668080618231032387306267658346317376121258116896544) (520738265406817178405056284471531857956920182876999036277857208538942055198319973540744346355) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (520738265406817178405056284471531857956920182876999036277857208538942055198319973540744346355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (520738265406817178405056284471531857956920182876999036277857208538942055198319973540744346355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 520738265406817178405056284471531857956920182876999036277857208538942055198319973540744346355 + (20764241513456663194514749501304704970668080618231032387306267658346317376121258116896544 : Int) * 3) * (520738265406817178405056284471531857956920182876999036277857208538942055198319973540744346355 : Int) = (173600186043785849464879942906678590690610729039617909791673042447305698050149445771698345329 : Int) * 3 * 520738265406817178405056284471531857956920182876999036277857208538942055198319973540744346355 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G006082F03LogY ^ 2) * q11EdgeS004G006082F03LogH2)) = N3.frac (173600186043785849464879942906678590690610729039617909791673042447305698050149445771698345329) (520738265406817178405056284471531857956920182876999036277857208538942055198319973540744346355) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (520738265406817178405056284471531857956920182876999036277857208538942055198319973540744346355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (520738265406817178405056284471531857956920182876999036277857208538942055198319973540744346355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (173600186043785849464879942906678590690610729039617909791673042447305698050149445771698345329 : Int) * 520738265406817178405056284471531857956920182876999036277857208538942055198319973540744346355 = (173600186043785849464879942906678590690610729039617909791673042447305698050149445771698345329 : Int) * 520738265406817178405056284471531857956920182876999036277857208538942055198319973540744346355 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G006082F03LogY ^ 2) * q11EdgeS004G006082F03LogH2)) = q11EdgeS004G006082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G006082F03LogY ^ 2) 1 4 q11EdgeS004G006082F03LogH2 q11EdgeS004G006082F03LogH1 q11EdgeS004G006082F03LogH2_exact hBridge32
theorem q11EdgeS004G006082F03LogH0_exact : hsum (q11EdgeS004G006082F03LogY ^ 2) 0 6 = q11EdgeS004G006082F03LogH0 := by
  have hBridge1 : q11EdgeS004G006082F03LogY = N3.frac (3936567347) (278814474291) := rfl
  have hInt2 : (278814474291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (278814474291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (77737511074166699952681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3936567347 : Int) * (3936567347 : Int) * (77737511074166699952681 : Int) = (15496562477466618409 : Int) * 278814474291 * 278814474291 := rfl
  have hBridge6 : (q11EdgeS004G006082F03LogY * q11EdgeS004G006082F03LogY) = N3.frac (15496562477466618409) (77737511074166699952681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082F03LogY ^ 2) = (q11EdgeS004G006082F03LogY * q11EdgeS004G006082F03LogY) := pow_two q11EdgeS004G006082F03LogY
  have hBridge8 : (q11EdgeS004G006082F03LogY ^ 2) = N3.frac (15496562477466618409) (77737511074166699952681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082F03LogH0 = N3.frac (40483586879933935921475453898963914416883954252087131742496259703541213016981901788283110286658029881111955125389316) (40480896673804808565558999014553942863342423767147820370359342095577536775255234599066361444634643289832896774827755) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G006082F03LogH1 = N3.frac (173600186043785849464879942906678590690610729039617909791673042447305698050149445771698345329) (520738265406817178405056284471531857956920182876999036277857208538942055198319973540744346355) := rfl
  have hInt19 : (77737511074166699952681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (520738265406817178405056284471531857956920182876999036277857208538942055198319973540744346355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40480896673804808565558999014553942863342423767147820370359342095577536775255234599066361444634643289832896774827755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (15496562477466618409 : Int) * (173600186043785849464879942906678590690610729039617909791673042447305698050149445771698345329 : Int) * (40480896673804808565558999014553942863342423767147820370359342095577536775255234599066361444634643289832896774827755 : Int) = (2690206129127355916454884409971553541530484939311372136917607963676241726667189216748842023386591279058350561561 : Int) * 77737511074166699952681 * 520738265406817178405056284471531857956920182876999036277857208538942055198319973540744346355 := rfl
  have hBridge23 : ((q11EdgeS004G006082F03LogY ^ 2) * q11EdgeS004G006082F03LogH1) = N3.frac (2690206129127355916454884409971553541530484939311372136917607963676241726667189216748842023386591279058350561561) (40480896673804808565558999014553942863342423767147820370359342095577536775255234599066361444634643289832896774827755) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40480896673804808565558999014553942863342423767147820370359342095577536775255234599066361444634643289832896774827755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (40480896673804808565558999014553942863342423767147820370359342095577536775255234599066361444634643289832896774827755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40480896673804808565558999014553942863342423767147820370359342095577536775255234599066361444634643289832896774827755 + (2690206129127355916454884409971553541530484939311372136917607963676241726667189216748842023386591279058350561561 : Int) * 1) * (40480896673804808565558999014553942863342423767147820370359342095577536775255234599066361444634643289832896774827755 : Int) = (40483586879933935921475453898963914416883954252087131742496259703541213016981901788283110286658029881111955125389316 : Int) * 1 * 40480896673804808565558999014553942863342423767147820370359342095577536775255234599066361444634643289832896774827755 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G006082F03LogY ^ 2) * q11EdgeS004G006082F03LogH1)) = N3.frac (40483586879933935921475453898963914416883954252087131742496259703541213016981901788283110286658029881111955125389316) (40480896673804808565558999014553942863342423767147820370359342095577536775255234599066361444634643289832896774827755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (40480896673804808565558999014553942863342423767147820370359342095577536775255234599066361444634643289832896774827755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (40480896673804808565558999014553942863342423767147820370359342095577536775255234599066361444634643289832896774827755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40483586879933935921475453898963914416883954252087131742496259703541213016981901788283110286658029881111955125389316 : Int) * 40480896673804808565558999014553942863342423767147820370359342095577536775255234599066361444634643289832896774827755 = (40483586879933935921475453898963914416883954252087131742496259703541213016981901788283110286658029881111955125389316 : Int) * 40480896673804808565558999014553942863342423767147820370359342095577536775255234599066361444634643289832896774827755 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G006082F03LogY ^ 2) * q11EdgeS004G006082F03LogH1)) = q11EdgeS004G006082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G006082F03LogY ^ 2) 0 5 q11EdgeS004G006082F03LogH1 q11EdgeS004G006082F03LogH0 q11EdgeS004G006082F03LogH1_exact hBridge32
theorem q11EdgeS004G006082F03LogP0_exact : (q11EdgeS004G006082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G006082F03LogP0 := by
  have hBridge1 : q11EdgeS004G006082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G006082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G006082F03LogP1_exact : (q11EdgeS004G006082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G006082F03LogP1 := by
  have hBridge1 : q11EdgeS004G006082F03LogP1 = N3.frac (15496562477466618409) (77737511074166699952681) := rfl
  have hBridge2 : q11EdgeS004G006082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G006082F03LogY = N3.frac (3936567347) (278814474291) := rfl
  have hInt4 : (278814474291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (278814474291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (77737511074166699952681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3936567347 : Int) * (3936567347 : Int) * (77737511074166699952681 : Int) = (15496562477466618409 : Int) * 278814474291 * 278814474291 := rfl
  have hBridge8 : (q11EdgeS004G006082F03LogY * q11EdgeS004G006082F03LogY) = N3.frac (15496562477466618409) (77737511074166699952681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082F03LogY ^ 2) = (q11EdgeS004G006082F03LogY * q11EdgeS004G006082F03LogY) := pow_two q11EdgeS004G006082F03LogY
  have hBridge10 : (q11EdgeS004G006082F03LogY ^ 2) = N3.frac (15496562477466618409) (77737511074166699952681) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (77737511074166699952681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (77737511074166699952681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (15496562477466618409 : Int) * (77737511074166699952681 : Int) = (15496562477466618409 : Int) * 1 * 77737511074166699952681 := rfl
  have hBridge15 : (q11EdgeS004G006082F03LogP0 * (q11EdgeS004G006082F03LogY ^ 2)) = N3.frac (15496562477466618409) (77737511074166699952681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (77737511074166699952681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (77737511074166699952681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15496562477466618409 : Int) * 77737511074166699952681 = (15496562477466618409 : Int) * 77737511074166699952681 := rfl
  have hBridge19 : (q11EdgeS004G006082F03LogP0 * (q11EdgeS004G006082F03LogY ^ 2)) = q11EdgeS004G006082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082F03LogY ^ 2) 0 q11EdgeS004G006082F03LogP0 q11EdgeS004G006082F03LogP1 q11EdgeS004G006082F03LogP0_exact hBridge19
theorem q11EdgeS004G006082F03LogP2_exact : (q11EdgeS004G006082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G006082F03LogP2 := by
  have hBridge1 : q11EdgeS004G006082F03LogP2 = N3.frac (240143448618026338185191410925617691281) (6043120628006190312311176815853011847639087761) := rfl
  have hBridge2 : q11EdgeS004G006082F03LogP1 = N3.frac (15496562477466618409) (77737511074166699952681) := rfl
  have hBridge3 : q11EdgeS004G006082F03LogY = N3.frac (3936567347) (278814474291) := rfl
  have hInt4 : (278814474291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (278814474291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (77737511074166699952681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3936567347 : Int) * (3936567347 : Int) * (77737511074166699952681 : Int) = (15496562477466618409 : Int) * 278814474291 * 278814474291 := rfl
  have hBridge8 : (q11EdgeS004G006082F03LogY * q11EdgeS004G006082F03LogY) = N3.frac (15496562477466618409) (77737511074166699952681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082F03LogY ^ 2) = (q11EdgeS004G006082F03LogY * q11EdgeS004G006082F03LogY) := pow_two q11EdgeS004G006082F03LogY
  have hBridge10 : (q11EdgeS004G006082F03LogY ^ 2) = N3.frac (15496562477466618409) (77737511074166699952681) := hBridge9.trans hBridge8
  have hInt11 : (77737511074166699952681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (77737511074166699952681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6043120628006190312311176815853011847639087761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15496562477466618409 : Int) * (15496562477466618409 : Int) * (6043120628006190312311176815853011847639087761 : Int) = (240143448618026338185191410925617691281 : Int) * 77737511074166699952681 * 77737511074166699952681 := rfl
  have hBridge15 : (q11EdgeS004G006082F03LogP1 * (q11EdgeS004G006082F03LogY ^ 2)) = N3.frac (240143448618026338185191410925617691281) (6043120628006190312311176815853011847639087761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6043120628006190312311176815853011847639087761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6043120628006190312311176815853011847639087761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (240143448618026338185191410925617691281 : Int) * 6043120628006190312311176815853011847639087761 = (240143448618026338185191410925617691281 : Int) * 6043120628006190312311176815853011847639087761 := rfl
  have hBridge19 : (q11EdgeS004G006082F03LogP1 * (q11EdgeS004G006082F03LogY ^ 2)) = q11EdgeS004G006082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082F03LogY ^ 2) 1 q11EdgeS004G006082F03LogP1 q11EdgeS004G006082F03LogP2 q11EdgeS004G006082F03LogP1_exact hBridge19
theorem q11EdgeS004G006082F03LogP3_exact : (q11EdgeS004G006082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G006082F03LogP3 := by
  have hBridge1 : q11EdgeS004G006082F03LogP3 = N3.frac (3721397955063539812044266194256684916279091607484793391929) (469777156742156441866575833184782921049046906901648133625324706237241) := rfl
  have hBridge2 : q11EdgeS004G006082F03LogP2 = N3.frac (240143448618026338185191410925617691281) (6043120628006190312311176815853011847639087761) := rfl
  have hBridge3 : q11EdgeS004G006082F03LogY = N3.frac (3936567347) (278814474291) := rfl
  have hInt4 : (278814474291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (278814474291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (77737511074166699952681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3936567347 : Int) * (3936567347 : Int) * (77737511074166699952681 : Int) = (15496562477466618409 : Int) * 278814474291 * 278814474291 := rfl
  have hBridge8 : (q11EdgeS004G006082F03LogY * q11EdgeS004G006082F03LogY) = N3.frac (15496562477466618409) (77737511074166699952681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082F03LogY ^ 2) = (q11EdgeS004G006082F03LogY * q11EdgeS004G006082F03LogY) := pow_two q11EdgeS004G006082F03LogY
  have hBridge10 : (q11EdgeS004G006082F03LogY ^ 2) = N3.frac (15496562477466618409) (77737511074166699952681) := hBridge9.trans hBridge8
  have hInt11 : (6043120628006190312311176815853011847639087761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (77737511074166699952681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (469777156742156441866575833184782921049046906901648133625324706237241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (240143448618026338185191410925617691281 : Int) * (15496562477466618409 : Int) * (469777156742156441866575833184782921049046906901648133625324706237241 : Int) = (3721397955063539812044266194256684916279091607484793391929 : Int) * 6043120628006190312311176815853011847639087761 * 77737511074166699952681 := rfl
  have hBridge15 : (q11EdgeS004G006082F03LogP2 * (q11EdgeS004G006082F03LogY ^ 2)) = N3.frac (3721397955063539812044266194256684916279091607484793391929) (469777156742156441866575833184782921049046906901648133625324706237241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (469777156742156441866575833184782921049046906901648133625324706237241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (469777156742156441866575833184782921049046906901648133625324706237241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3721397955063539812044266194256684916279091607484793391929 : Int) * 469777156742156441866575833184782921049046906901648133625324706237241 = (3721397955063539812044266194256684916279091607484793391929 : Int) * 469777156742156441866575833184782921049046906901648133625324706237241 := rfl
  have hBridge19 : (q11EdgeS004G006082F03LogP2 * (q11EdgeS004G006082F03LogY ^ 2)) = q11EdgeS004G006082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082F03LogY ^ 2) 2 q11EdgeS004G006082F03LogP2 q11EdgeS004G006082F03LogP3 q11EdgeS004G006082F03LogP2_exact hBridge19
theorem q11EdgeS004G006082F03LogP4_exact : (q11EdgeS004G006082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G006082F03LogP4 := by
  have hBridge1 : q11EdgeS004G006082F03LogP4 = N3.frac (57668875914158655995168410609921990909158996717442909551314302832368623420961) (36519306924633931992042908261639896532043753084880451894810765274159572702219842300259993121) := rfl
  have hBridge2 : q11EdgeS004G006082F03LogP3 = N3.frac (3721397955063539812044266194256684916279091607484793391929) (469777156742156441866575833184782921049046906901648133625324706237241) := rfl
  have hBridge3 : q11EdgeS004G006082F03LogY = N3.frac (3936567347) (278814474291) := rfl
  have hInt4 : (278814474291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (278814474291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (77737511074166699952681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3936567347 : Int) * (3936567347 : Int) * (77737511074166699952681 : Int) = (15496562477466618409 : Int) * 278814474291 * 278814474291 := rfl
  have hBridge8 : (q11EdgeS004G006082F03LogY * q11EdgeS004G006082F03LogY) = N3.frac (15496562477466618409) (77737511074166699952681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082F03LogY ^ 2) = (q11EdgeS004G006082F03LogY * q11EdgeS004G006082F03LogY) := pow_two q11EdgeS004G006082F03LogY
  have hBridge10 : (q11EdgeS004G006082F03LogY ^ 2) = N3.frac (15496562477466618409) (77737511074166699952681) := hBridge9.trans hBridge8
  have hInt11 : (469777156742156441866575833184782921049046906901648133625324706237241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (77737511074166699952681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (36519306924633931992042908261639896532043753084880451894810765274159572702219842300259993121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3721397955063539812044266194256684916279091607484793391929 : Int) * (15496562477466618409 : Int) * (36519306924633931992042908261639896532043753084880451894810765274159572702219842300259993121 : Int) = (57668875914158655995168410609921990909158996717442909551314302832368623420961 : Int) * 469777156742156441866575833184782921049046906901648133625324706237241 * 77737511074166699952681 := rfl
  have hBridge15 : (q11EdgeS004G006082F03LogP3 * (q11EdgeS004G006082F03LogY ^ 2)) = N3.frac (57668875914158655995168410609921990909158996717442909551314302832368623420961) (36519306924633931992042908261639896532043753084880451894810765274159572702219842300259993121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (36519306924633931992042908261639896532043753084880451894810765274159572702219842300259993121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (36519306924633931992042908261639896532043753084880451894810765274159572702219842300259993121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (57668875914158655995168410609921990909158996717442909551314302832368623420961 : Int) * 36519306924633931992042908261639896532043753084880451894810765274159572702219842300259993121 = (57668875914158655995168410609921990909158996717442909551314302832368623420961 : Int) * 36519306924633931992042908261639896532043753084880451894810765274159572702219842300259993121 := rfl
  have hBridge19 : (q11EdgeS004G006082F03LogP3 * (q11EdgeS004G006082F03LogY ^ 2)) = q11EdgeS004G006082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082F03LogY ^ 2) 3 q11EdgeS004G006082F03LogP3 q11EdgeS004G006082F03LogP4 q11EdgeS004G006082F03LogP3_exact hBridge19
theorem q11EdgeS004G006082F03LogP5_exact : (q11EdgeS004G006082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G006082F03LogP5 := by
  have hBridge1 : q11EdgeS004G006082F03LogP5 = N3.frac (893669338609029460647361017787489603665868943170636198118931564308663614583991648642605959071049) (2838920026474622938363877852968718070935702446007769220778447367741801280342574893960498075338013945001268085507401) := rfl
  have hBridge2 : q11EdgeS004G006082F03LogP4 = N3.frac (57668875914158655995168410609921990909158996717442909551314302832368623420961) (36519306924633931992042908261639896532043753084880451894810765274159572702219842300259993121) := rfl
  have hBridge3 : q11EdgeS004G006082F03LogY = N3.frac (3936567347) (278814474291) := rfl
  have hInt4 : (278814474291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (278814474291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (77737511074166699952681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3936567347 : Int) * (3936567347 : Int) * (77737511074166699952681 : Int) = (15496562477466618409 : Int) * 278814474291 * 278814474291 := rfl
  have hBridge8 : (q11EdgeS004G006082F03LogY * q11EdgeS004G006082F03LogY) = N3.frac (15496562477466618409) (77737511074166699952681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082F03LogY ^ 2) = (q11EdgeS004G006082F03LogY * q11EdgeS004G006082F03LogY) := pow_two q11EdgeS004G006082F03LogY
  have hBridge10 : (q11EdgeS004G006082F03LogY ^ 2) = N3.frac (15496562477466618409) (77737511074166699952681) := hBridge9.trans hBridge8
  have hInt11 : (36519306924633931992042908261639896532043753084880451894810765274159572702219842300259993121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (77737511074166699952681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2838920026474622938363877852968718070935702446007769220778447367741801280342574893960498075338013945001268085507401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (57668875914158655995168410609921990909158996717442909551314302832368623420961 : Int) * (15496562477466618409 : Int) * (2838920026474622938363877852968718070935702446007769220778447367741801280342574893960498075338013945001268085507401 : Int) = (893669338609029460647361017787489603665868943170636198118931564308663614583991648642605959071049 : Int) * 36519306924633931992042908261639896532043753084880451894810765274159572702219842300259993121 * 77737511074166699952681 := rfl
  have hBridge15 : (q11EdgeS004G006082F03LogP4 * (q11EdgeS004G006082F03LogY ^ 2)) = N3.frac (893669338609029460647361017787489603665868943170636198118931564308663614583991648642605959071049) (2838920026474622938363877852968718070935702446007769220778447367741801280342574893960498075338013945001268085507401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2838920026474622938363877852968718070935702446007769220778447367741801280342574893960498075338013945001268085507401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2838920026474622938363877852968718070935702446007769220778447367741801280342574893960498075338013945001268085507401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (893669338609029460647361017787489603665868943170636198118931564308663614583991648642605959071049 : Int) * 2838920026474622938363877852968718070935702446007769220778447367741801280342574893960498075338013945001268085507401 = (893669338609029460647361017787489603665868943170636198118931564308663614583991648642605959071049 : Int) * 2838920026474622938363877852968718070935702446007769220778447367741801280342574893960498075338013945001268085507401 := rfl
  have hBridge19 : (q11EdgeS004G006082F03LogP4 * (q11EdgeS004G006082F03LogY ^ 2)) = q11EdgeS004G006082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082F03LogY ^ 2) 4 q11EdgeS004G006082F03LogP4 q11EdgeS004G006082F03LogP5 q11EdgeS004G006082F03LogP4_exact hBridge19
theorem q11EdgeS004G006082F03LogP6_exact : (q11EdgeS004G006082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G006082F03LogP6 := by
  have hBridge1 : q11EdgeS004G006082F03LogP6 = N3.frac (13848802739951095878209270477279540660364725409304334649852566541080613655095064747989746868795915512664025002341041) (220690576996744621685114836947811640432597635616296058089443894236816562821525501612187407300437458964544543238886593672797753208575292081) := rfl
  have hBridge2 : q11EdgeS004G006082F03LogP5 = N3.frac (893669338609029460647361017787489603665868943170636198118931564308663614583991648642605959071049) (2838920026474622938363877852968718070935702446007769220778447367741801280342574893960498075338013945001268085507401) := rfl
  have hBridge3 : q11EdgeS004G006082F03LogY = N3.frac (3936567347) (278814474291) := rfl
  have hInt4 : (278814474291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (278814474291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (77737511074166699952681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3936567347 : Int) * (3936567347 : Int) * (77737511074166699952681 : Int) = (15496562477466618409 : Int) * 278814474291 * 278814474291 := rfl
  have hBridge8 : (q11EdgeS004G006082F03LogY * q11EdgeS004G006082F03LogY) = N3.frac (15496562477466618409) (77737511074166699952681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082F03LogY ^ 2) = (q11EdgeS004G006082F03LogY * q11EdgeS004G006082F03LogY) := pow_two q11EdgeS004G006082F03LogY
  have hBridge10 : (q11EdgeS004G006082F03LogY ^ 2) = N3.frac (15496562477466618409) (77737511074166699952681) := hBridge9.trans hBridge8
  have hInt11 : (2838920026474622938363877852968718070935702446007769220778447367741801280342574893960498075338013945001268085507401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (77737511074166699952681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (220690576996744621685114836947811640432597635616296058089443894236816562821525501612187407300437458964544543238886593672797753208575292081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (893669338609029460647361017787489603665868943170636198118931564308663614583991648642605959071049 : Int) * (15496562477466618409 : Int) * (220690576996744621685114836947811640432597635616296058089443894236816562821525501612187407300437458964544543238886593672797753208575292081 : Int) = (13848802739951095878209270477279540660364725409304334649852566541080613655095064747989746868795915512664025002341041 : Int) * 2838920026474622938363877852968718070935702446007769220778447367741801280342574893960498075338013945001268085507401 * 77737511074166699952681 := rfl
  have hBridge15 : (q11EdgeS004G006082F03LogP5 * (q11EdgeS004G006082F03LogY ^ 2)) = N3.frac (13848802739951095878209270477279540660364725409304334649852566541080613655095064747989746868795915512664025002341041) (220690576996744621685114836947811640432597635616296058089443894236816562821525501612187407300437458964544543238886593672797753208575292081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (220690576996744621685114836947811640432597635616296058089443894236816562821525501612187407300437458964544543238886593672797753208575292081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (220690576996744621685114836947811640432597635616296058089443894236816562821525501612187407300437458964544543238886593672797753208575292081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13848802739951095878209270477279540660364725409304334649852566541080613655095064747989746868795915512664025002341041 : Int) * 220690576996744621685114836947811640432597635616296058089443894236816562821525501612187407300437458964544543238886593672797753208575292081 = (13848802739951095878209270477279540660364725409304334649852566541080613655095064747989746868795915512664025002341041 : Int) * 220690576996744621685114836947811640432597635616296058089443894236816562821525501612187407300437458964544543238886593672797753208575292081 := rfl
  have hBridge19 : (q11EdgeS004G006082F03LogP5 * (q11EdgeS004G006082F03LogY ^ 2)) = q11EdgeS004G006082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082F03LogY ^ 2) 5 q11EdgeS004G006082F03LogP5 q11EdgeS004G006082F03LogP6 q11EdgeS004G006082F03LogP5_exact hBridge19
def q11EdgeS004G006082F03LogPositive : QI := ⟨((30013022535 : Rat) / 8589934592), ((1920833442241 : Rat) / 549755813888)⟩
theorem q11EdgeS004G006082F03LogPositive_exact : logPos q11EdgeS004G006082F03LogArgument q11EdgeS004G006082F03LogK = q11EdgeS004G006082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G006082F03LogArgument q11EdgeS004G006082F03LogK q11EdgeS004G006082F03LogDown q11EdgeS004G006082F03LogUp q11EdgeS004G006082F03LogY q11EdgeS004G006082F03LogH0 q11EdgeS004G006082F03LogP6 q11EdgeS004G006082F03LogPositive
    q11EdgeS004G006082F03LogDown_exact q11EdgeS004G006082F03LogUp_exact q11EdgeS004G006082F03LogY_exact q11EdgeS004G006082F03LogH0_exact q11EdgeS004G006082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G006082F03LogDown = N3.frac (141375520819) (137438953472) := rfl
  have hBridge5 : q11EdgeS004G006082F03LogUp = N3.frac (1131004166553) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G006082F03LogY = N3.frac (3936567347) (278814474291) := rfl
  have hBridge7 : q11EdgeS004G006082F03LogH0 = N3.frac (40483586879933935921475453898963914416883954252087131742496259703541213016981901788283110286658029881111955125389316) (40480896673804808565558999014553942863342423767147820370359342095577536775255234599066361444634643289832896774827755) := rfl
  have hBridge8 : q11EdgeS004G006082F03LogP6 = N3.frac (13848802739951095878209270477279540660364725409304334649852566541080613655095064747989746868795915512664025002341041) (220690576996744621685114836947811640432597635616296058089443894236816562821525501612187407300437458964544543238886593672797753208575292081) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (141375520819 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141375520818 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G006082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (278814474291 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 278814474290 rfl
  have hInt15 : (0 : Int) * 278814474291 ≤ (3936567347 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3936567347 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G006082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (278814474291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (40480896673804808565558999014553942863342423767147820370359342095577536775255234599066361444634643289832896774827755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (11286659924935178210954226118787044637304069137755063333048240885139077192021507652084561725607999371421069859511269912400746705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3936567347 : Int) * (40483586879933935921475453898963914416883954252087131742496259703541213016981901788283110286658029881111955125389316 : Int) * (11286659924935178210954226118787044637304069137755063333048240885139077192021507652084561725607999371421069859511269912400746705 : Int) = (159366366200985541665670627880665182624807919797008009416397988218592239431422311069716199146057810185335614597936872028264652 : Int) * 278814474291 * 40480896673804808565558999014553942863342423767147820370359342095577536775255234599066361444634643289832896774827755 := rfl
  have hBridge21 : (q11EdgeS004G006082F03LogY * q11EdgeS004G006082F03LogH0) = N3.frac (159366366200985541665670627880665182624807919797008009416397988218592239431422311069716199146057810185335614597936872028264652) (11286659924935178210954226118787044637304069137755063333048240885139077192021507652084561725607999371421069859511269912400746705) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (11286659924935178210954226118787044637304069137755063333048240885139077192021507652084561725607999371421069859511269912400746705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (11286659924935178210954226118787044637304069137755063333048240885139077192021507652084561725607999371421069859511269912400746705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (159366366200985541665670627880665182624807919797008009416397988218592239431422311069716199146057810185335614597936872028264652 : Int) * (11286659924935178210954226118787044637304069137755063333048240885139077192021507652084561725607999371421069859511269912400746705 : Int) = (318732732401971083331341255761330365249615839594016018832795976437184478862844622139432398292115620370671229195873744056529304 : Int) * 1 * 11286659924935178210954226118787044637304069137755063333048240885139077192021507652084561725607999371421069859511269912400746705 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G006082F03LogY * q11EdgeS004G006082F03LogH0)) = N3.frac (318732732401971083331341255761330365249615839594016018832795976437184478862844622139432398292115620370671229195873744056529304) (11286659924935178210954226118787044637304069137755063333048240885139077192021507652084561725607999371421069859511269912400746705) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (278814474291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (220690576996744621685114836947811640432597635616296058089443894236816562821525501612187407300437458964544543238886593672797753208575292081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (61531727206324809313516971803568285530105029593887163228823897228177814620485208390652104925041765615523372031402884043048832428014878534655790389571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3936567347 : Int) * (13848802739951095878209270477279540660364725409304334649852566541080613655095064747989746868795915512664025002341041 : Int) * (61531727206324809313516971803568285530105029593887163228823897228177814620485208390652104925041765615523372031402884043048832428014878534655790389571 : Int) = (54516744661135616411024902993549745154750595156888653768170291809762677809369552067787221414497494214123965805807340558588227 : Int) * 278814474291 * 220690576996744621685114836947811640432597635616296058089443894236816562821525501612187407300437458964544543238886593672797753208575292081 := rfl
  have hBridge31 : (q11EdgeS004G006082F03LogY * q11EdgeS004G006082F03LogP6) = N3.frac (54516744661135616411024902993549745154750595156888653768170291809762677809369552067787221414497494214123965805807340558588227) (61531727206324809313516971803568285530105029593887163228823897228177814620485208390652104925041765615523372031402884043048832428014878534655790389571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (278814474291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (278814474291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (77737511074166699952681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3936567347 : Int) * (3936567347 : Int) * (77737511074166699952681 : Int) = (15496562477466618409 : Int) * 278814474291 * 278814474291 := rfl
  have hBridge36 : (q11EdgeS004G006082F03LogY * q11EdgeS004G006082F03LogY) = N3.frac (15496562477466618409) (77737511074166699952681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G006082F03LogY ^ 2) = (q11EdgeS004G006082F03LogY * q11EdgeS004G006082F03LogY) := pow_two q11EdgeS004G006082F03LogY
  have hBridge38 : (q11EdgeS004G006082F03LogY ^ 2) = N3.frac (15496562477466618409) (77737511074166699952681) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (77737511074166699952681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (77737511074166699952681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 77737511074166699952681 - (15496562477466618409 : Int) * 1) * (77737511074166699952681 : Int) = (77722014511689233334272 : Int) * 1 * 77737511074166699952681 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G006082F03LogY ^ 2)) = N3.frac (77722014511689233334272) (77737511074166699952681) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (61531727206324809313516971803568285530105029593887163228823897228177814620485208390652104925041765615523372031402884043048832428014878534655790389571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (77737511074166699952681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (61519461181315473546164521099141555190164313453272912499052840349692560213105458512952271304669074715384426944162456732198465180617973036888937725952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (77722014511689233334272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (54516744661135616411024902993549745154750595156888653768170291809762677809369552067787221414497494214123965805807340558588227 : Int) * 77737511074166699952681 * (61519461181315473546164521099141555190164313453272912499052840349692560213105458512952271304669074715384426944162456732198465180617973036888937725952 : Int) = (54516744661135616411024902993549745154750595156888653768170291809762677809369552067787221414497494214123965805807340558588227 : Int) * 61531727206324809313516971803568285530105029593887163228823897228177814620485208390652104925041765615523372031402884043048832428014878534655790389571 * (77722014511689233334272 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G006082F03LogY * q11EdgeS004G006082F03LogP6) / ((1 : Rat) - (q11EdgeS004G006082F03LogY ^ 2))) = N3.frac (54516744661135616411024902993549745154750595156888653768170291809762677809369552067787221414497494214123965805807340558588227) (61519461181315473546164521099141555190164313453272912499052840349692560213105458512952271304669074715384426944162456732198465180617973036888937725952) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (61519461181315473546164521099141555190164313453272912499052840349692560213105458512952271304669074715384426944162456732198465180617973036888937725952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (30759730590657736773082260549570777595082156726636456249526420174846280106552729256476135652334537357692213472081228366099232590308986518444468862976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (54516744661135616411024902993549745154750595156888653768170291809762677809369552067787221414497494214123965805807340558588227 : Int) * (30759730590657736773082260549570777595082156726636456249526420174846280106552729256476135652334537357692213472081228366099232590308986518444468862976 : Int) = (54516744661135616411024902993549745154750595156888653768170291809762677809369552067787221414497494214123965805807340558588227 : Int) * 1 * 61519461181315473546164521099141555190164313453272912499052840349692560213105458512952271304669074715384426944162456732198465180617973036888937725952 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G006082F03LogY * q11EdgeS004G006082F03LogP6) / ((1 : Rat) - (q11EdgeS004G006082F03LogY ^ 2)))) = N3.frac (54516744661135616411024902993549745154750595156888653768170291809762677809369552067787221414497494214123965805807340558588227) (30759730590657736773082260549570777595082156726636456249526420174846280106552729256476135652334537357692213472081228366099232590308986518444468862976) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS004G006082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS004G006082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS004G006082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G006082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1131004166553 : Int) * 137438953472 - (141375520819 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge70 : (q11EdgeS004G006082F03LogUp - q11EdgeS004G006082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1131004166552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (141375520819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 137438953472 * (1131004166552 : Int) = (1 : Int) * 1099511627776 * (141375520819 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G006082F03LogUp - q11EdgeS004G006082F03LogDown) / q11EdgeS004G006082F03LogDown) = N3.frac (1) (1131004166552) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (11286659924935178210954226118787044637304069137755063333048240885139077192021507652084561725607999371421069859511269912400746705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (30759730590657736773082260549570777595082156726636456249526420174846280106552729256476135652334537357692213472081228366099232590308986518444468862976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (11842496277403228657636670311584749374106630339755035656067671767315817841022800763743312226148796882711502186751272920948204547268959809601120512245760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((318732732401971083331341255761330365249615839594016018832795976437184478862844622139432398292115620370671229195873744056529304 : Int) * 30759730590657736773082260549570777595082156726636456249526420174846280106552729256476135652334537357692213472081228366099232590308986518444468862976 - (54516744661135616411024902993549745154750595156888653768170291809762677809369552067787221414497494214123965805807340558588227 : Int) * 11286659924935178210954226118787044637304069137755063333048240885139077192021507652084561725607999371421069859511269912400746705) * (11842496277403228657636670311584749374106630339755035656067671767315817841022800763743312226148796882711502186751272920948204547268959809601120512245760 : Int) = (334429425716800828242254079047385798279116402086745978179038759295101636914291457371216646090988144594051055282015804616755947414264321291032882872893 : Int) * 11286659924935178210954226118787044637304069137755063333048240885139077192021507652084561725607999371421069859511269912400746705 * 30759730590657736773082260549570777595082156726636456249526420174846280106552729256476135652334537357692213472081228366099232590308986518444468862976 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G006082F03LogY * q11EdgeS004G006082F03LogH0)) - ((2 : Rat) * ((q11EdgeS004G006082F03LogY * q11EdgeS004G006082F03LogP6) / ((1 : Rat) - (q11EdgeS004G006082F03LogY ^ 2))))) = N3.frac (334429425716800828242254079047385798279116402086745978179038759295101636914291457371216646090988144594051055282015804616755947414264321291032882872893) (11842496277403228657636670311584749374106630339755035656067671767315817841022800763743312226148796882711502186751272920948204547268959809601120512245760) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G006082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (11842496277403228657636670311584749374106630339755035656067671767315817841022800763743312226148796882711502186751272920948204547268959809601120512245760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (225877690837921689179166227561659800989277464671230996247628627153698307819801345133653873942352235464315456137681444567646113343600460235617075200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((334429425716800828242254079047385798279116402086745978179038759295101636914291457371216646090988144594051055282015804616755947414264321291032882872893 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 11842496277403228657636670311584749374106630339755035656067671767315817841022800763743312226148796882711502186751272920948204547268959809601120512245760) * (225877690837921689179166227561659800989277464671230996247628627153698307819801345133653873942352235464315456137681444567646113343600460235617075200000000000000000000 : Int) = (789211157857614142885657867703374332133344593775132013796228180213954514934725933562725785449881680316773019231706475963046620485731585890549114931556648591628801417 : Int) * 11842496277403228657636670311584749374106630339755035656067671767315817841022800763743312226148796882711502186751272920948204547268959809601120512245760 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G006082F03LogY * q11EdgeS004G006082F03LogH0)) - ((2 : Rat) * ((q11EdgeS004G006082F03LogY * q11EdgeS004G006082F03LogP6) / ((1 : Rat) - (q11EdgeS004G006082F03LogY ^ 2))))) + ((q11EdgeS004G006082F03LogK : Rat) * L2.lo)) = N3.frac (789211157857614142885657867703374332133344593775132013796228180213954514934725933562725785449881680316773019231706475963046620485731585890549114931556648591628801417) (225877690837921689179166227561659800989277464671230996247628627153698307819801345133653873942352235464315456137681444567646113343600460235617075200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (11286659924935178210954226118787044637304069137755063333048240885139077192021507652084561725607999371421069859511269912400746705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (30759730590657736773082260549570777595082156726636456249526420174846280106552729256476135652334537357692213472081228366099232590308986518444468862976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (11842496277403228657636670311584749374106630339755035656067671767315817841022800763743312226148796882711502186751272920948204547268959809601120512245760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((318732732401971083331341255761330365249615839594016018832795976437184478862844622139432398292115620370671229195873744056529304 : Int) * 30759730590657736773082260549570777595082156726636456249526420174846280106552729256476135652334537357692213472081228366099232590308986518444468862976 + (54516744661135616411024902993549745154750595156888653768170291809762677809369552067787221414497494214123965805807340558588227 : Int) * 11286659924935178210954226118787044637304069137755063333048240885139077192021507652084561725607999371421069859511269912400746705) * (11842496277403228657636670311584749374106630339755035656067671767315817841022800763743312226148796882711502186751272920948204547268959809601120512245760 : Int) = (334429425716800828242296056940774872703752891262051011482807917253372441177692948495910163352901359149143251442504967687300822867934792943262995807683 : Int) * 11286659924935178210954226118787044637304069137755063333048240885139077192021507652084561725607999371421069859511269912400746705 * 30759730590657736773082260549570777595082156726636456249526420174846280106552729256476135652334537357692213472081228366099232590308986518444468862976 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G006082F03LogY * q11EdgeS004G006082F03LogH0)) + ((2 : Rat) * ((q11EdgeS004G006082F03LogY * q11EdgeS004G006082F03LogP6) / ((1 : Rat) - (q11EdgeS004G006082F03LogY ^ 2))))) = N3.frac (334429425716800828242296056940774872703752891262051011482807917253372441177692948495910163352901359149143251442504967687300822867934792943262995807683) (11842496277403228657636670311584749374106630339755035656067671767315817841022800763743312226148796882711502186751272920948204547268959809601120512245760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (11842496277403228657636670311584749374106630339755035656067671767315817841022800763743312226148796882711502186751272920948204547268959809601120512245760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1131004166552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (11842496277403228657636670311584749374106630339755035656067671767315817841022800763743312226148796882711502186751272920948204547268959809601120512245760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((334429425716800828242296056940774872703752891262051011482807917253372441177692948495910163352901359149143251442504967687300822867934792943262995807683 : Int) * 1131004166552 + (1 : Int) * 11842496277403228657636670311584749374106630339755035656067671767315817841022800763743312226148796882711502186751272920948204547268959809601120512245760) * (11842496277403228657636670311584749374106630339755035656067671767315817841022800763743312226148796882711502186751272920948204547268959809601120512245760 : Int) = (334429425727271608658168864493346593772519634729685053730554195082124246505565473149402171051673817938146862974013250939158182132447831203157223898563 : Int) * 11842496277403228657636670311584749374106630339755035656067671767315817841022800763743312226148796882711502186751272920948204547268959809601120512245760 * 1131004166552 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G006082F03LogY * q11EdgeS004G006082F03LogH0)) + ((2 : Rat) * ((q11EdgeS004G006082F03LogY * q11EdgeS004G006082F03LogP6) / ((1 : Rat) - (q11EdgeS004G006082F03LogY ^ 2))))) + ((q11EdgeS004G006082F03LogUp - q11EdgeS004G006082F03LogDown) / q11EdgeS004G006082F03LogDown)) = N3.frac (334429425727271608658168864493346593772519634729685053730554195082124246505565473149402171051673817938146862974013250939158182132447831203157223898563) (11842496277403228657636670311584749374106630339755035656067671767315817841022800763743312226148796882711502186751272920948204547268959809601120512245760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G006082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (11842496277403228657636670311584749374106630339755035656067671767315817841022800763743312226148796882711502186751272920948204547268959809601120512245760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (225877690837921689179166227561659800989277464671230996247628627153698307819801345133653873942352235464315456137681444567646113343600460235617075200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((334429425727271608658168864493346593772519634729685053730554195082124246505565473149402171051673817938146862974013250939158182132447831203157223898563 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 11842496277403228657636670311584749374106630339755035656067671767315817841022800763743312226148796882711502186751272920948204547268959809601120512245760) * (225877690837921689179166227561659800989277464671230996247628627153698307819801345133653873942352235464315456137681444567646113343600460235617075200000000000000000000 : Int) = (789211157857813857173895005818932516543088600584383089968523723645919347009303501132740064131938101161095459738121679643770950351224213502031074537002792677474855543 : Int) * 11842496277403228657636670311584749374106630339755035656067671767315817841022800763743312226148796882711502186751272920948204547268959809601120512245760 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G006082F03LogY * q11EdgeS004G006082F03LogH0)) + ((2 : Rat) * ((q11EdgeS004G006082F03LogY * q11EdgeS004G006082F03LogP6) / ((1 : Rat) - (q11EdgeS004G006082F03LogY ^ 2))))) + ((q11EdgeS004G006082F03LogUp - q11EdgeS004G006082F03LogDown) / q11EdgeS004G006082F03LogDown)) + ((q11EdgeS004G006082F03LogK : Rat) * L2.hi)) = N3.frac (789211157857813857173895005818932516543088600584383089968523723645919347009303501132740064131938101161095459738121679643770950351224213502031074537002792677474855543) (225877690837921689179166227561659800989277464671230996247628627153698307819801345133653873942352235464315456137681444567646113343600460235617075200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (225877690837921689179166227561659800989277464671230996247628627153698307819801345133653873942352235464315456137681444567646113343600460235617075200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3841666884480 : Int) * 225877690837921689179166227561659800989277464671230996247628627153698307819801345133653873942352235464315456137681444567646113343600460235617075200000000000000000000 ≤ (789211157857614142885657867703374332133344593775132013796228180213954514934725933562725785449881680316773019231706475963046620485731585890549114931556648591628801417 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 151762772782282002322055887656197399023628557345696930559696353960758787876572252728575252737037094614971213475142058551907965478435918998084626537001333169525358592 rfl
  have hInt114 : (789211157857614142885657867703374332133344593775132013796228180213954514934725933562725785449881680316773019231706475963046620485731585890549114931556648591628801417 : Int) * 1099511627776 < ((3841666884480 : Int)+1) * 225877690837921689179166227561659800989277464671230996247628627153698307819801345133653873942352235464315456137681444567646113343600460235617075200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74114918055639686857110339905462401965648907325534065687932273192939519943229092405078621205315140849344242662539386015738147865164541237532448662998666830474641407 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G006082F03LogY * q11EdgeS004G006082F03LogH0)) - ((2 : Rat) * ((q11EdgeS004G006082F03LogY * q11EdgeS004G006082F03LogP6) / ((1 : Rat) - (q11EdgeS004G006082F03LogY ^ 2))))) + ((q11EdgeS004G006082F03LogK : Rat) * L2.lo))) = N3.frac (3841666884480) 1099511627776 := root129_rdn_cert (3841666884480 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (225877690837921689179166227561659800989277464671230996247628627153698307819801345133653873942352235464315456137681444567646113343600460235617075200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3841666884482 : Int)-1) * 225877690837921689179166227561659800989277464671230996247628627153698307819801345133653873942352235464315456137681444567646113343600460235617075200000000000000000000 < (789211157857813857173895005818932516543088600584383089968523723645919347009303501132740064131938101161095459738121679643770950351224213502031074537002792677474855543 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 145473264094101292076002191291356280334429790354906327742225751112336826537799308865272624408147708164154126845255139118831969362767772204836149868231787394386362367 rfl
  have hInt118 : (789211157857813857173895005818932516543088600584383089968523723645919347009303501132740064131938101161095459738121679643770950351224213502031074537002792677474855543 : Int) * 1099511627776 ≤ (3841666884482 : Int) * 225877690837921689179166227561659800989277464671230996247628627153698307819801345133653873942352235464315456137681444567646113343600460235617075200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 80404426743820397103164036270303520654847674316324668505402876041361481282002036268381249534204527300161329292426305448814143980832688030780925331768212605613637632 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G006082F03LogY * q11EdgeS004G006082F03LogH0)) + ((2 : Rat) * ((q11EdgeS004G006082F03LogY * q11EdgeS004G006082F03LogP6) / ((1 : Rat) - (q11EdgeS004G006082F03LogY ^ 2))))) + ((q11EdgeS004G006082F03LogUp - q11EdgeS004G006082F03LogDown) / q11EdgeS004G006082F03LogDown)) + ((q11EdgeS004G006082F03LogK : Rat) * L2.hi))) = N3.frac (3841666884482) 1099511627776 := root129_rup_cert (3841666884482 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G006082F03LogPositive.lo = N3.frac (30013022535) (8589934592) := rfl
  have hBridge121 : q11EdgeS004G006082F03LogPositive.hi = N3.frac (1920833442241) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3841666884480 : Int) * 8589934592 = (30013022535 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G006082F03LogY * q11EdgeS004G006082F03LogH0)) - ((2 : Rat) * ((q11EdgeS004G006082F03LogY * q11EdgeS004G006082F03LogP6) / ((1 : Rat) - (q11EdgeS004G006082F03LogY ^ 2))))) + ((q11EdgeS004G006082F03LogK : Rat) * L2.lo))) = q11EdgeS004G006082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3841666884482 : Int) * 549755813888 = (1920833442241 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G006082F03LogY * q11EdgeS004G006082F03LogH0)) + ((2 : Rat) * ((q11EdgeS004G006082F03LogY * q11EdgeS004G006082F03LogP6) / ((1 : Rat) - (q11EdgeS004G006082F03LogY ^ 2))))) + ((q11EdgeS004G006082F03LogUp - q11EdgeS004G006082F03LogDown) / q11EdgeS004G006082F03LogDown)) + ((q11EdgeS004G006082F03LogK : Rat) * L2.hi))) = q11EdgeS004G006082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G006082F03LogValue : QI := ⟨((30013022535 : Rat) / 8589934592), ((1920833442241 : Rat) / 549755813888)⟩
theorem q11EdgeS004G006082F03LogValue_exact : logI q11EdgeS004G006082F03LogArgument = q11EdgeS004G006082F03LogValue := by
  refine q11LogI082_exact q11EdgeS004G006082F03LogArgument q11EdgeS004G006082F03LogK q11EdgeS004G006082F03LogPositive q11EdgeS004G006082F03LogValue q11EdgeS004G006082F03LogK_exact q11EdgeS004G006082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G006082F03LogArgument = N3.frac (60663155416100291144042777890991792416758921) (1842937639238312068403657790713748025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1842937639238312068403657790713748025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1842937639238312068403657790713748024999999 rfl
  have hInt7 : (0 : Int) * 1842937639238312068403657790713748025000000 < (60663155416100291144042777890991792416758921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60663155416100291144042777890991792416758920 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G006082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G006082F03LogPositive.lo = N3.frac (30013022535) (8589934592) := rfl
  have hBridge10 : q11EdgeS004G006082F03LogPositive.hi = N3.frac (1920833442241) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G006082F03LogValue.lo = N3.frac (30013022535) (8589934592) := rfl
  have hBridge12 : q11EdgeS004G006082F03LogValue.hi = N3.frac (1920833442241) (549755813888) := rfl
  have hInt13 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (30013022535 : Int) * 8589934592 = (30013022535 : Int) * 8589934592 := rfl
  have hBridge16 : q11EdgeS004G006082F03LogPositive.lo = q11EdgeS004G006082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1920833442241 : Int) * 549755813888 = (1920833442241 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G006082F03LogPositive.hi = q11EdgeS004G006082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G006082F03AtanMagnitude : Rat := ((2581088535583262333887 : Rat) / 279879569225000000000)
def q11EdgeS004G006082F03AtanReduced : Rat := ((279879569225000000000 : Rat) / 2581088535583262333887)
def q11EdgeS004G006082F03AtanRatio : Rat := ((279879569225000000000 : Rat) / 2581088535583262333887)
def q11EdgeS004G006082F03AtanDown : Rat := ((119225216995 : Rat) / 1099511627776)
def q11EdgeS004G006082F03AtanUp : Rat := ((29806304249 : Rat) / 274877906944)
def q11EdgeS004G006082F03AtanIndex : Nat := 0
theorem q11EdgeS004G006082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G006082F03AtanArgument = q11EdgeS004G006082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS004G006082F03AtanArgument = N3.frac (2581088535583262333887) (279879569225000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (279879569225000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 279879569224999999999 rfl
  have hInt5 : (0 : Int) * 279879569225000000000 ≤ (2581088535583262333887 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2581088535583262333887 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G006082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G006082F03AtanMagnitude = N3.frac (2581088535583262333887) (279879569225000000000) := rfl
  have hInt8 : (279879569225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (279879569225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2581088535583262333887 : Int) * 279879569225000000000 = (2581088535583262333887 : Int) * 279879569225000000000 := rfl
  have hBridge11 : q11EdgeS004G006082F03AtanArgument = q11EdgeS004G006082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G006082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS004G006082F03AtanMagnitude = q11EdgeS004G006082F03AtanReduced := by
  have hBridge1 : q11EdgeS004G006082F03AtanMagnitude = N3.frac (2581088535583262333887) (279879569225000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (279879569225000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 279879569224999999999 rfl
  have hInt5 : (1 : Int) * 279879569225000000000 < (2581088535583262333887 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2301208966358262333886 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G006082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (279879569225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2581088535583262333887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2581088535583262333887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 279879569225000000000 * (2581088535583262333887 : Int) = (279879569225000000000 : Int) * 1 * (2581088535583262333887 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G006082F03AtanMagnitude) = N3.frac (279879569225000000000) (2581088535583262333887) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G006082F03AtanReduced = N3.frac (279879569225000000000) (2581088535583262333887) := rfl
  have hInt14 : (2581088535583262333887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2581088535583262333887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (279879569225000000000 : Int) * 2581088535583262333887 = (279879569225000000000 : Int) * 2581088535583262333887 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G006082F03AtanMagnitude) = q11EdgeS004G006082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G006082F03AtanIndex_exact : atIdx q11EdgeS004G006082F03AtanReduced = q11EdgeS004G006082F03AtanIndex := by
  have hBridge1 : q11EdgeS004G006082F03AtanReduced = N3.frac (279879569225000000000) (2581088535583262333887) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2581088535583262333887 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2581088535583262333886 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (279879569225000000000 : Int) * 8 < (1 : Int) * 2581088535583262333887 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 342051981783262333886 rfl
  have hBridge13 : q11EdgeS004G006082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS004G006082F03AtanIndex]
theorem q11EdgeS004G006082F03AtanRatio_exact : (q11EdgeS004G006082F03AtanReduced - (q11EdgeS004G006082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS004G006082F03AtanReduced * ((q11EdgeS004G006082F03AtanIndex : Rat) / 4)) = q11EdgeS004G006082F03AtanRatio := by
  have hBridge1 : q11EdgeS004G006082F03AtanReduced = N3.frac (279879569225000000000) (2581088535583262333887) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS004G006082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS004G006082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS004G006082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G006082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2581088535583262333887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2581088535583262333887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((279879569225000000000 : Int) * 1 - (0 : Int) * 2581088535583262333887) * (2581088535583262333887 : Int) = (279879569225000000000 : Int) * 2581088535583262333887 * 1 := rfl
  have hBridge16 : (q11EdgeS004G006082F03AtanReduced - ((q11EdgeS004G006082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (279879569225000000000) (2581088535583262333887) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2581088535583262333887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (279879569225000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2581088535583262333887 * 1 := rfl
  have hBridge22 : (q11EdgeS004G006082F03AtanReduced * ((q11EdgeS004G006082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G006082F03AtanReduced * ((q11EdgeS004G006082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2581088535583262333887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2581088535583262333887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (279879569225000000000 : Int) * 1 * (2581088535583262333887 : Int) = (279879569225000000000 : Int) * 2581088535583262333887 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G006082F03AtanReduced - ((q11EdgeS004G006082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G006082F03AtanReduced * ((q11EdgeS004G006082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (279879569225000000000) (2581088535583262333887) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G006082F03AtanRatio = N3.frac (279879569225000000000) (2581088535583262333887) := rfl
  have hInt35 : (2581088535583262333887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2581088535583262333887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (279879569225000000000 : Int) * 2581088535583262333887 = (279879569225000000000 : Int) * 2581088535583262333887 := rfl
  have hBridge38 : ((q11EdgeS004G006082F03AtanReduced - ((q11EdgeS004G006082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G006082F03AtanReduced * ((q11EdgeS004G006082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G006082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G006082F03AtanDown_exact : rdn q11EdgeS004G006082F03AtanRatio = q11EdgeS004G006082F03AtanDown := by
  have hBridge1 : q11EdgeS004G006082F03AtanRatio = N3.frac (279879569225000000000) (2581088535583262333887) := rfl
  have hInt2 : 0 < (2581088535583262333887 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (119225216995 : Int) * 2581088535583262333887 ≤ (279879569225000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1604194145912283190435 rfl
  have hInt4 : (279879569225000000000 : Int) * 1099511627776 < ((119225216995 : Int)+1) * 2581088535583262333887 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 976894389670979143451 rfl
  have hBridge5 : (rdn q11EdgeS004G006082F03AtanRatio) = N3.frac (119225216995) 1099511627776 := root129_rdn_cert (119225216995 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G006082F03AtanDown = N3.frac (119225216995) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (119225216995 : Int) * 1099511627776 = (119225216995 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G006082F03AtanRatio) = q11EdgeS004G006082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G006082F03AtanUp_exact : rup q11EdgeS004G006082F03AtanRatio = q11EdgeS004G006082F03AtanUp := by
  have hBridge1 : q11EdgeS004G006082F03AtanRatio = N3.frac (279879569225000000000) (2581088535583262333887) := rfl
  have hInt2 : 0 < (2581088535583262333887 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((119225216996 : Int)-1) * 2581088535583262333887 < (279879569225000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1604194145912283190434 rfl
  have hInt4 : (279879569225000000000 : Int) * 1099511627776 ≤ (119225216996 : Int) * 2581088535583262333887 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 976894389670979143452 rfl
  have hBridge5 : (rup q11EdgeS004G006082F03AtanRatio) = N3.frac (119225216996) 1099511627776 := root129_rup_cert (119225216996 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G006082F03AtanUp = N3.frac (29806304249) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (119225216996 : Int) * 274877906944 = (29806304249 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G006082F03AtanRatio) = q11EdgeS004G006082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G006082F03AtanH0 : Rat := ((1782534539933058527816029707483737114685802186245187894290813616698032790510853564192846502709096605363494888026992866714793 : Rat) / (693 * 2 ^ 400))
def q11EdgeS004G006082F03AtanH1 : Rat := ((489961020579756711193933382288338691874986238257139702354360334141533793198023411475260249527986591 : Rat) / (693 * 2 ^ 320))
def q11EdgeS004G006082F03AtanH2 : Rat := ((1214234660379338056289644307682992381804975618620331831148093010648046504893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G006082F03AtanH3 : Rat := ((143378188204978859915867170345409335061651546745199 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G006082F03AtanH4 : Rat := ((13170252144453377390297711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G006082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G006082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G006082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G006082F03AtanP1 : Rat := ((14214652367504836830025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G006082F03AtanP2 : Rat := ((202056341929010862770982146063299690741500625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G006082F03AtanP3 : Rat := ((2872160659170581089602142878998515595003507593153731392236556265625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G006082F03AtanP4 : Rat := ((40826765313733353224576729966240400591483760341987258431621317093652119944435676875390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G006082F03AtanP5 : Rat := ((580338276224424161801736467827747868637300063088980709131202320128499826385515185058888497957146775058603515625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G006082F03AtanP6 : Rat := ((8249306852087186870478355386442921920163003038014833648993757104076644552400549582822998761477261582911814693307664866806445556640625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G006082F03AtanH6_exact : hsum (-q11EdgeS004G006082F03AtanDown ^ 2) 6 0 = q11EdgeS004G006082F03AtanH6 := by
  have hBridge1 : q11EdgeS004G006082F03AtanDown = N3.frac (119225216995) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (119225216995 : Int) * (119225216995 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14214652367504836830025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G006082F03AtanDown * q11EdgeS004G006082F03AtanDown) = N3.frac (14214652367504836830025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082F03AtanDown ^ 2) = (q11EdgeS004G006082F03AtanDown * q11EdgeS004G006082F03AtanDown) := pow_two q11EdgeS004G006082F03AtanDown
  have hBridge8 : (q11EdgeS004G006082F03AtanDown ^ 2) = N3.frac (14214652367504836830025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G006082F03AtanDown ^ 2)) = N3.frac (-14214652367504836830025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14214652367504836830025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G006082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G006082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G006082F03AtanH5_exact : hsum (-q11EdgeS004G006082F03AtanDown ^ 2) 5 1 = q11EdgeS004G006082F03AtanH5 := by
  have hBridge1 : q11EdgeS004G006082F03AtanDown = N3.frac (119225216995) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (119225216995 : Int) * (119225216995 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14214652367504836830025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G006082F03AtanDown * q11EdgeS004G006082F03AtanDown) = N3.frac (14214652367504836830025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082F03AtanDown ^ 2) = (q11EdgeS004G006082F03AtanDown * q11EdgeS004G006082F03AtanDown) := pow_two q11EdgeS004G006082F03AtanDown
  have hBridge8 : (q11EdgeS004G006082F03AtanDown ^ 2) = N3.frac (14214652367504836830025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G006082F03AtanDown ^ 2)) = N3.frac (-14214652367504836830025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14214652367504836830025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G006082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G006082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-14214652367504836830025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G006082F03AtanDown ^ 2)) * q11EdgeS004G006082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G006082F03AtanDown ^ 2)) * q11EdgeS004G006082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G006082F03AtanDown ^ 2)) * q11EdgeS004G006082F03AtanH6)) = q11EdgeS004G006082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G006082F03AtanDown ^ 2) 5 0 q11EdgeS004G006082F03AtanH6 q11EdgeS004G006082F03AtanH5 q11EdgeS004G006082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0cc893758ededb28 : q11EdgeS004G006082F03AtanH4 = N3.frac (13170252144453377390297711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G006082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082F03AtanH4_exact : hsum (-q11EdgeS004G006082F03AtanDown ^ 2) 4 2 = q11EdgeS004G006082F03AtanH4 := by
  have hBridge1 : q11EdgeS004G006082F03AtanDown = N3.frac (119225216995) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (119225216995 : Int) * (119225216995 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14214652367504836830025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G006082F03AtanDown * q11EdgeS004G006082F03AtanDown) = N3.frac (14214652367504836830025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082F03AtanDown ^ 2) = (q11EdgeS004G006082F03AtanDown * q11EdgeS004G006082F03AtanDown) := pow_two q11EdgeS004G006082F03AtanDown
  have hBridge8 : (q11EdgeS004G006082F03AtanDown ^ 2) = N3.frac (14214652367504836830025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G006082F03AtanDown ^ 2)) = N3.frac (-14214652367504836830025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14214652367504836830025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G006082F03AtanH4 = N3.frac (13170252144453377390297711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0cc893758ededb28
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G006082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-14214652367504836830025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-14214652367504836830025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G006082F03AtanDown ^ 2)) * q11EdgeS004G006082F03AtanH5) = N3.frac (-14214652367504836830025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-14214652367504836830025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13170252144453377390297711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G006082F03AtanDown ^ 2)) * q11EdgeS004G006082F03AtanH5)) = N3.frac (13170252144453377390297711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13170252144453377390297711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13170252144453377390297711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G006082F03AtanDown ^ 2)) * q11EdgeS004G006082F03AtanH5)) = q11EdgeS004G006082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G006082F03AtanDown ^ 2) 4 1 q11EdgeS004G006082F03AtanH5 q11EdgeS004G006082F03AtanH4 q11EdgeS004G006082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_8e20d94a5e5f5fdd : q11EdgeS004G006082F03AtanH3 = N3.frac (143378188204978859915867170345409335061651546745199) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G006082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082F03AtanH3_exact : hsum (-q11EdgeS004G006082F03AtanDown ^ 2) 3 3 = q11EdgeS004G006082F03AtanH3 := by
  have hBridge1 : q11EdgeS004G006082F03AtanDown = N3.frac (119225216995) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (119225216995 : Int) * (119225216995 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14214652367504836830025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G006082F03AtanDown * q11EdgeS004G006082F03AtanDown) = N3.frac (14214652367504836830025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082F03AtanDown ^ 2) = (q11EdgeS004G006082F03AtanDown * q11EdgeS004G006082F03AtanDown) := pow_two q11EdgeS004G006082F03AtanDown
  have hBridge8 : (q11EdgeS004G006082F03AtanDown ^ 2) = N3.frac (14214652367504836830025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G006082F03AtanDown ^ 2)) = N3.frac (-14214652367504836830025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14214652367504836830025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G006082F03AtanH3 = N3.frac (143378188204978859915867170345409335061651546745199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8e20d94a5e5f5fdd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G006082F03AtanH4 = N3.frac (13170252144453377390297711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0cc893758ededb28
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-14214652367504836830025 : Int) * (13170252144453377390297711 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-187210555825789855185375441928954840612253572775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G006082F03AtanDown ^ 2)) * q11EdgeS004G006082F03AtanH4) = N3.frac (-187210555825789855185375441928954840612253572775) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-187210555825789855185375441928954840612253572775 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143378188204978859915867170345409335061651546745199 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G006082F03AtanDown ^ 2)) * q11EdgeS004G006082F03AtanH4)) = N3.frac (143378188204978859915867170345409335061651546745199) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143378188204978859915867170345409335061651546745199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143378188204978859915867170345409335061651546745199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G006082F03AtanDown ^ 2)) * q11EdgeS004G006082F03AtanH4)) = q11EdgeS004G006082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G006082F03AtanDown ^ 2) 3 2 q11EdgeS004G006082F03AtanH4 q11EdgeS004G006082F03AtanH3 q11EdgeS004G006082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ec32a5e5af9163c5 : q11EdgeS004G006082F03AtanH2 = N3.frac (1214234660379338056289644307682992381804975618620331831148093010648046504893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G006082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082F03AtanH2_exact : hsum (-q11EdgeS004G006082F03AtanDown ^ 2) 2 4 = q11EdgeS004G006082F03AtanH2 := by
  have hBridge1 : q11EdgeS004G006082F03AtanDown = N3.frac (119225216995) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (119225216995 : Int) * (119225216995 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14214652367504836830025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G006082F03AtanDown * q11EdgeS004G006082F03AtanDown) = N3.frac (14214652367504836830025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082F03AtanDown ^ 2) = (q11EdgeS004G006082F03AtanDown * q11EdgeS004G006082F03AtanDown) := pow_two q11EdgeS004G006082F03AtanDown
  have hBridge8 : (q11EdgeS004G006082F03AtanDown ^ 2) = N3.frac (14214652367504836830025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G006082F03AtanDown ^ 2)) = N3.frac (-14214652367504836830025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14214652367504836830025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G006082F03AtanH2 = N3.frac (1214234660379338056289644307682992381804975618620331831148093010648046504893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ec32a5e5af9163c5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G006082F03AtanH3 = N3.frac (143378188204978859915867170345409335061651546745199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8e20d94a5e5f5fdd
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-14214652367504836830025 : Int) * (143378188204978859915867170345409335061651546745199 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-2038071102416456822316172066370029932694144382894421366036017369547799975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G006082F03AtanDown ^ 2)) * q11EdgeS004G006082F03AtanH3) = N3.frac (-2038071102416456822316172066370029932694144382894421366036017369547799975) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-2038071102416456822316172066370029932694144382894421366036017369547799975 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1214234660379338056289644307682992381804975618620331831148093010648046504893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G006082F03AtanDown ^ 2)) * q11EdgeS004G006082F03AtanH3)) = N3.frac (1214234660379338056289644307682992381804975618620331831148093010648046504893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1214234660379338056289644307682992381804975618620331831148093010648046504893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1214234660379338056289644307682992381804975618620331831148093010648046504893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G006082F03AtanDown ^ 2)) * q11EdgeS004G006082F03AtanH3)) = q11EdgeS004G006082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G006082F03AtanDown ^ 2) 2 3 q11EdgeS004G006082F03AtanH3 q11EdgeS004G006082F03AtanH2 q11EdgeS004G006082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_7d9c06af27a3c545 : q11EdgeS004G006082F03AtanH1 = N3.frac (489961020579756711193933382288338691874986238257139702354360334141533793198023411475260249527986591) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G006082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082F03AtanH1_exact : hsum (-q11EdgeS004G006082F03AtanDown ^ 2) 1 5 = q11EdgeS004G006082F03AtanH1 := by
  have hBridge1 : q11EdgeS004G006082F03AtanDown = N3.frac (119225216995) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (119225216995 : Int) * (119225216995 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14214652367504836830025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G006082F03AtanDown * q11EdgeS004G006082F03AtanDown) = N3.frac (14214652367504836830025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082F03AtanDown ^ 2) = (q11EdgeS004G006082F03AtanDown * q11EdgeS004G006082F03AtanDown) := pow_two q11EdgeS004G006082F03AtanDown
  have hBridge8 : (q11EdgeS004G006082F03AtanDown ^ 2) = N3.frac (14214652367504836830025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G006082F03AtanDown ^ 2)) = N3.frac (-14214652367504836830025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14214652367504836830025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G006082F03AtanH1 = N3.frac (489961020579756711193933382288338691874986238257139702354360334141533793198023411475260249527986591) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7d9c06af27a3c545
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G006082F03AtanH2 = N3.frac (1214234660379338056289644307682992381804975618620331831148093010648046504893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ec32a5e5af9163c5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-14214652367504836830025 : Int) * (1214234660379338056289644307682992381804975618620331831148093010648046504893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-3451984717973517839316631836827846598238506407247087503406277265398963457304555580043992554362465 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G006082F03AtanDown ^ 2)) * q11EdgeS004G006082F03AtanH2) = N3.frac (-3451984717973517839316631836827846598238506407247087503406277265398963457304555580043992554362465) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-3451984717973517839316631836827846598238506407247087503406277265398963457304555580043992554362465 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (489961020579756711193933382288338691874986238257139702354360334141533793198023411475260249527986591 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G006082F03AtanDown ^ 2)) * q11EdgeS004G006082F03AtanH2)) = N3.frac (489961020579756711193933382288338691874986238257139702354360334141533793198023411475260249527986591) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (489961020579756711193933382288338691874986238257139702354360334141533793198023411475260249527986591 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (489961020579756711193933382288338691874986238257139702354360334141533793198023411475260249527986591 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G006082F03AtanDown ^ 2)) * q11EdgeS004G006082F03AtanH2)) = q11EdgeS004G006082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G006082F03AtanDown ^ 2) 1 4 q11EdgeS004G006082F03AtanH2 q11EdgeS004G006082F03AtanH1 q11EdgeS004G006082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c4545b997745c5c1 : q11EdgeS004G006082F03AtanH0 = N3.frac (1782534539933058527816029707483737114685802186245187894290813616698032790510853564192846502709096605363494888026992866714793) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G006082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082F03AtanH0_exact : hsum (-q11EdgeS004G006082F03AtanDown ^ 2) 0 6 = q11EdgeS004G006082F03AtanH0 := by
  have hBridge1 : q11EdgeS004G006082F03AtanDown = N3.frac (119225216995) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (119225216995 : Int) * (119225216995 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14214652367504836830025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G006082F03AtanDown * q11EdgeS004G006082F03AtanDown) = N3.frac (14214652367504836830025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082F03AtanDown ^ 2) = (q11EdgeS004G006082F03AtanDown * q11EdgeS004G006082F03AtanDown) := pow_two q11EdgeS004G006082F03AtanDown
  have hBridge8 : (q11EdgeS004G006082F03AtanDown ^ 2) = N3.frac (14214652367504836830025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G006082F03AtanDown ^ 2)) = N3.frac (-14214652367504836830025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14214652367504836830025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G006082F03AtanH0 = N3.frac (1782534539933058527816029707483737114685802186245187894290813616698032790510853564192846502709096605363494888026992866714793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c4545b997745c5c1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G006082F03AtanH1 = N3.frac (489961020579756711193933382288338691874986238257139702354360334141533793198023411475260249527986591) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7d9c06af27a3c545
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-14214652367504836830025 : Int) * (489961020579756711193933382288338691874986238257139702354360334141533793198023411475260249527986591 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-6964625581169124815522278714350114224683928185464000100833317384636011546817383685497727114038911821586010150121146194775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G006082F03AtanDown ^ 2)) * q11EdgeS004G006082F03AtanH1) = N3.frac (-6964625581169124815522278714350114224683928185464000100833317384636011546817383685497727114038911821586010150121146194775) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-6964625581169124815522278714350114224683928185464000100833317384636011546817383685497727114038911821586010150121146194775 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1782534539933058527816029707483737114685802186245187894290813616698032790510853564192846502709096605363494888026992866714793 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G006082F03AtanDown ^ 2)) * q11EdgeS004G006082F03AtanH1)) = N3.frac (1782534539933058527816029707483737114685802186245187894290813616698032790510853564192846502709096605363494888026992866714793) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1782534539933058527816029707483737114685802186245187894290813616698032790510853564192846502709096605363494888026992866714793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1782534539933058527816029707483737114685802186245187894290813616698032790510853564192846502709096605363494888026992866714793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G006082F03AtanDown ^ 2)) * q11EdgeS004G006082F03AtanH1)) = q11EdgeS004G006082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G006082F03AtanDown ^ 2) 0 5 q11EdgeS004G006082F03AtanH1 q11EdgeS004G006082F03AtanH0 q11EdgeS004G006082F03AtanH1_exact hBridge33
theorem q11EdgeS004G006082F03AtanP0_exact : (q11EdgeS004G006082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G006082F03AtanP0 := by
  have hBridge1 : q11EdgeS004G006082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G006082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a54dde9dd26f0571 : q11EdgeS004G006082F03AtanP1 = N3.frac (14214652367504836830025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G006082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082F03AtanP1_exact : (q11EdgeS004G006082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G006082F03AtanP1 := by
  have hBridge1 : q11EdgeS004G006082F03AtanP1 = N3.frac (14214652367504836830025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a54dde9dd26f0571
  have hBridge2 : q11EdgeS004G006082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G006082F03AtanDown = N3.frac (119225216995) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (119225216995 : Int) * (119225216995 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14214652367504836830025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G006082F03AtanDown * q11EdgeS004G006082F03AtanDown) = N3.frac (14214652367504836830025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082F03AtanDown ^ 2) = (q11EdgeS004G006082F03AtanDown * q11EdgeS004G006082F03AtanDown) := pow_two q11EdgeS004G006082F03AtanDown
  have hBridge10 : (q11EdgeS004G006082F03AtanDown ^ 2) = N3.frac (14214652367504836830025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (14214652367504836830025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14214652367504836830025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G006082F03AtanP0 * (q11EdgeS004G006082F03AtanDown ^ 2)) = N3.frac (14214652367504836830025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14214652367504836830025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (14214652367504836830025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G006082F03AtanP0 * (q11EdgeS004G006082F03AtanDown ^ 2)) = q11EdgeS004G006082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082F03AtanDown ^ 2) 0 q11EdgeS004G006082F03AtanP0 q11EdgeS004G006082F03AtanP1 q11EdgeS004G006082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a7f6df55578d770c : q11EdgeS004G006082F03AtanP2 = N3.frac (202056341929010862770982146063299690741500625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G006082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082F03AtanP2_exact : (q11EdgeS004G006082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G006082F03AtanP2 := by
  have hBridge1 : q11EdgeS004G006082F03AtanP2 = N3.frac (202056341929010862770982146063299690741500625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a7f6df55578d770c
  have hBridge2 : q11EdgeS004G006082F03AtanP1 = N3.frac (14214652367504836830025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a54dde9dd26f0571
  have hBridge3 : q11EdgeS004G006082F03AtanDown = N3.frac (119225216995) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (119225216995 : Int) * (119225216995 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14214652367504836830025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G006082F03AtanDown * q11EdgeS004G006082F03AtanDown) = N3.frac (14214652367504836830025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082F03AtanDown ^ 2) = (q11EdgeS004G006082F03AtanDown * q11EdgeS004G006082F03AtanDown) := pow_two q11EdgeS004G006082F03AtanDown
  have hBridge10 : (q11EdgeS004G006082F03AtanDown ^ 2) = N3.frac (14214652367504836830025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14214652367504836830025 : Int) * (14214652367504836830025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (202056341929010862770982146063299690741500625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G006082F03AtanP1 * (q11EdgeS004G006082F03AtanDown ^ 2)) = N3.frac (202056341929010862770982146063299690741500625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (202056341929010862770982146063299690741500625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (202056341929010862770982146063299690741500625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G006082F03AtanP1 * (q11EdgeS004G006082F03AtanDown ^ 2)) = q11EdgeS004G006082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082F03AtanDown ^ 2) 1 q11EdgeS004G006082F03AtanP1 q11EdgeS004G006082F03AtanP2 q11EdgeS004G006082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f6e01b3dba643c5f : q11EdgeS004G006082F03AtanP3 = N3.frac (2872160659170581089602142878998515595003507593153731392236556265625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G006082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082F03AtanP3_exact : (q11EdgeS004G006082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G006082F03AtanP3 := by
  have hBridge1 : q11EdgeS004G006082F03AtanP3 = N3.frac (2872160659170581089602142878998515595003507593153731392236556265625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f6e01b3dba643c5f
  have hBridge2 : q11EdgeS004G006082F03AtanP2 = N3.frac (202056341929010862770982146063299690741500625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a7f6df55578d770c
  have hBridge3 : q11EdgeS004G006082F03AtanDown = N3.frac (119225216995) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (119225216995 : Int) * (119225216995 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14214652367504836830025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G006082F03AtanDown * q11EdgeS004G006082F03AtanDown) = N3.frac (14214652367504836830025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082F03AtanDown ^ 2) = (q11EdgeS004G006082F03AtanDown * q11EdgeS004G006082F03AtanDown) := pow_two q11EdgeS004G006082F03AtanDown
  have hBridge10 : (q11EdgeS004G006082F03AtanDown ^ 2) = N3.frac (14214652367504836830025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (202056341929010862770982146063299690741500625 : Int) * (14214652367504836830025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2872160659170581089602142878998515595003507593153731392236556265625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G006082F03AtanP2 * (q11EdgeS004G006082F03AtanDown ^ 2)) = N3.frac (2872160659170581089602142878998515595003507593153731392236556265625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2872160659170581089602142878998515595003507593153731392236556265625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2872160659170581089602142878998515595003507593153731392236556265625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G006082F03AtanP2 * (q11EdgeS004G006082F03AtanDown ^ 2)) = q11EdgeS004G006082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082F03AtanDown ^ 2) 2 q11EdgeS004G006082F03AtanP2 q11EdgeS004G006082F03AtanP3 q11EdgeS004G006082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_7f0425c56fa48924 : q11EdgeS004G006082F03AtanP4 = N3.frac (40826765313733353224576729966240400591483760341987258431621317093652119944435676875390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G006082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082F03AtanP4_exact : (q11EdgeS004G006082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G006082F03AtanP4 := by
  have hBridge1 : q11EdgeS004G006082F03AtanP4 = N3.frac (40826765313733353224576729966240400591483760341987258431621317093652119944435676875390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7f0425c56fa48924
  have hBridge2 : q11EdgeS004G006082F03AtanP3 = N3.frac (2872160659170581089602142878998515595003507593153731392236556265625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f6e01b3dba643c5f
  have hBridge3 : q11EdgeS004G006082F03AtanDown = N3.frac (119225216995) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (119225216995 : Int) * (119225216995 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14214652367504836830025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G006082F03AtanDown * q11EdgeS004G006082F03AtanDown) = N3.frac (14214652367504836830025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082F03AtanDown ^ 2) = (q11EdgeS004G006082F03AtanDown * q11EdgeS004G006082F03AtanDown) := pow_two q11EdgeS004G006082F03AtanDown
  have hBridge10 : (q11EdgeS004G006082F03AtanDown ^ 2) = N3.frac (14214652367504836830025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2872160659170581089602142878998515595003507593153731392236556265625 : Int) * (14214652367504836830025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (40826765313733353224576729966240400591483760341987258431621317093652119944435676875390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G006082F03AtanP3 * (q11EdgeS004G006082F03AtanDown ^ 2)) = N3.frac (40826765313733353224576729966240400591483760341987258431621317093652119944435676875390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (40826765313733353224576729966240400591483760341987258431621317093652119944435676875390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (40826765313733353224576729966240400591483760341987258431621317093652119944435676875390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G006082F03AtanP3 * (q11EdgeS004G006082F03AtanDown ^ 2)) = q11EdgeS004G006082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082F03AtanDown ^ 2) 3 q11EdgeS004G006082F03AtanP3 q11EdgeS004G006082F03AtanP4 q11EdgeS004G006082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_661d23d89a5bac78 : q11EdgeS004G006082F03AtanP5 = N3.frac (580338276224424161801736467827747868637300063088980709131202320128499826385515185058888497957146775058603515625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G006082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082F03AtanP5_exact : (q11EdgeS004G006082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G006082F03AtanP5 := by
  have hBridge1 : q11EdgeS004G006082F03AtanP5 = N3.frac (580338276224424161801736467827747868637300063088980709131202320128499826385515185058888497957146775058603515625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_661d23d89a5bac78
  have hBridge2 : q11EdgeS004G006082F03AtanP4 = N3.frac (40826765313733353224576729966240400591483760341987258431621317093652119944435676875390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7f0425c56fa48924
  have hBridge3 : q11EdgeS004G006082F03AtanDown = N3.frac (119225216995) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (119225216995 : Int) * (119225216995 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14214652367504836830025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G006082F03AtanDown * q11EdgeS004G006082F03AtanDown) = N3.frac (14214652367504836830025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082F03AtanDown ^ 2) = (q11EdgeS004G006082F03AtanDown * q11EdgeS004G006082F03AtanDown) := pow_two q11EdgeS004G006082F03AtanDown
  have hBridge10 : (q11EdgeS004G006082F03AtanDown ^ 2) = N3.frac (14214652367504836830025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (40826765313733353224576729966240400591483760341987258431621317093652119944435676875390625 : Int) * (14214652367504836830025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (580338276224424161801736467827747868637300063088980709131202320128499826385515185058888497957146775058603515625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G006082F03AtanP4 * (q11EdgeS004G006082F03AtanDown ^ 2)) = N3.frac (580338276224424161801736467827747868637300063088980709131202320128499826385515185058888497957146775058603515625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (580338276224424161801736467827747868637300063088980709131202320128499826385515185058888497957146775058603515625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (580338276224424161801736467827747868637300063088980709131202320128499826385515185058888497957146775058603515625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G006082F03AtanP4 * (q11EdgeS004G006082F03AtanDown ^ 2)) = q11EdgeS004G006082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082F03AtanDown ^ 2) 4 q11EdgeS004G006082F03AtanP4 q11EdgeS004G006082F03AtanP5 q11EdgeS004G006082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a26de59fcfe28306 : q11EdgeS004G006082F03AtanP6 = N3.frac (8249306852087186870478355386442921920163003038014833648993757104076644552400549582822998761477261582911814693307664866806445556640625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G006082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082F03AtanP6_exact : (q11EdgeS004G006082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G006082F03AtanP6 := by
  have hBridge1 : q11EdgeS004G006082F03AtanP6 = N3.frac (8249306852087186870478355386442921920163003038014833648993757104076644552400549582822998761477261582911814693307664866806445556640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a26de59fcfe28306
  have hBridge2 : q11EdgeS004G006082F03AtanP5 = N3.frac (580338276224424161801736467827747868637300063088980709131202320128499826385515185058888497957146775058603515625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_661d23d89a5bac78
  have hBridge3 : q11EdgeS004G006082F03AtanDown = N3.frac (119225216995) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (119225216995 : Int) * (119225216995 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14214652367504836830025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G006082F03AtanDown * q11EdgeS004G006082F03AtanDown) = N3.frac (14214652367504836830025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082F03AtanDown ^ 2) = (q11EdgeS004G006082F03AtanDown * q11EdgeS004G006082F03AtanDown) := pow_two q11EdgeS004G006082F03AtanDown
  have hBridge10 : (q11EdgeS004G006082F03AtanDown ^ 2) = N3.frac (14214652367504836830025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (580338276224424161801736467827747868637300063088980709131202320128499826385515185058888497957146775058603515625 : Int) * (14214652367504836830025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (8249306852087186870478355386442921920163003038014833648993757104076644552400549582822998761477261582911814693307664866806445556640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G006082F03AtanP5 * (q11EdgeS004G006082F03AtanDown ^ 2)) = N3.frac (8249306852087186870478355386442921920163003038014833648993757104076644552400549582822998761477261582911814693307664866806445556640625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8249306852087186870478355386442921920163003038014833648993757104076644552400549582822998761477261582911814693307664866806445556640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (8249306852087186870478355386442921920163003038014833648993757104076644552400549582822998761477261582911814693307664866806445556640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G006082F03AtanP5 * (q11EdgeS004G006082F03AtanDown ^ 2)) = q11EdgeS004G006082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082F03AtanDown ^ 2) 5 q11EdgeS004G006082F03AtanP5 q11EdgeS004G006082F03AtanP6 q11EdgeS004G006082F03AtanP5_exact hBridge19
def q11EdgeS004G006082F03AtanSeries : QI := ⟨((3340020103580632279801383019106889117156947177390393805223000392941593437746424058679809487974267649331738604738260197491587902397822377516929835796056591966705 : Rat) / (9009 * 2 ^ 520)), ((3340020103610119278694884624338888495676387359482581926568996851646984112974518563668614572524558176664528651370386797385052400968693314764223557019677346881039 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS004G006082F03AtanShifted : QI := ⟨((3340020103580632279801383019106889117156947177390393805223000392941593437746424058679809487974267649331738604738260197491587902397822377516929835796056591966705 : Rat) / (9009 * 2 ^ 520)), ((3340020103610119278694884624338888495676387359482581926568996851646984112974518563668614572524558176664528651370386797385052400968693314764223557019677346881039 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS004G006082F03AtanPositive : QI := ⟨((4313745456782748105906656883194569359690674450408972331825111544637598828998397529268534527578940962055250036966768533254961835736381031854913228282243627592025631559954593057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4313745456785560205272665070539338936318894058986652805160563368373109490248624628520120629196598073773115064979895308053158690780191453309575055483928996418377054685430155999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS004G006082F03AtanValue : QI := ⟨((50260863335 : Rat) / 34359738368), ((804173813361 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_23edb5c7437b3441 : q11EdgeS004G006082F03AtanSeries.lo = N3.frac (3340020103580632279801383019106889117156947177390393805223000392941593437746424058679809487974267649331738604738260197491587902397822377516929835796056591966705) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G006082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7ad936134e63141f : q11EdgeS004G006082F03AtanSeries.hi = N3.frac (3340020103610119278694884624338888495676387359482581926568996851646984112974518563668614572524558176664528651370386797385052400968693314764223557019677346881039) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G006082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082F03AtanSeries_exact : atser q11EdgeS004G006082F03AtanRatio = q11EdgeS004G006082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G006082F03AtanRatio q11EdgeS004G006082F03AtanDown q11EdgeS004G006082F03AtanUp q11EdgeS004G006082F03AtanH0 q11EdgeS004G006082F03AtanP6 q11EdgeS004G006082F03AtanSeries
    q11EdgeS004G006082F03AtanDown_exact q11EdgeS004G006082F03AtanUp_exact q11EdgeS004G006082F03AtanH0_exact q11EdgeS004G006082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G006082F03AtanDown = N3.frac (119225216995) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G006082F03AtanUp = N3.frac (29806304249) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G006082F03AtanH0 = N3.frac (1782534539933058527816029707483737114685802186245187894290813616698032790510853564192846502709096605363494888026992866714793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c4545b997745c5c1
  have hBridge7 : q11EdgeS004G006082F03AtanP6 = N3.frac (8249306852087186870478355386442921920163003038014833648993757104076644552400549582822998761477261582911814693307664866806445556640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a26de59fcfe28306
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (119225216995 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 119225216995 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G006082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (119225216995 : Int) * (1782534539933058527816029707483737114685802186245187894290813616698032790510853564192846502709096605363494888026992866714793 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (212523067324601395752901385314114932931949966900727930971369375085923714838281893093561286312218898134880558876591451951388308201507035 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G006082F03AtanDown * q11EdgeS004G006082F03AtanH0) = N3.frac (212523067324601395752901385314114932931949966900727930971369375085923714838281893093561286312218898134880558876591451951388308201507035) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (119225216995 : Int) * (8249306852087186870478355386442921920163003038014833648993757104076644552400549582822998761477261582911814693307664866806445556640625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (983525399498435223291896880399384447113276102978162775830108354133860745871440172169328752013742758981038290758835718041736244155132078857421875 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G006082F03AtanDown * q11EdgeS004G006082F03AtanP6) = N3.frac (983525399498435223291896880399384447113276102978162775830108354133860745871440172169328752013742758981038290758835718041736244155132078857421875) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (983525399498435223291896880399384447113276102978162775830108354133860745871440172169328752013742758981038290758835718041736244155132078857421875 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (983525399498435223291896880399384447113276102978162775830108354133860745871440172169328752013742758981038290758835718041736244155132078857421875 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G006082F03AtanDown * q11EdgeS004G006082F03AtanP6) / (13 : Rat)) = N3.frac (983525399498435223291896880399384447113276102978162775830108354133860745871440172169328752013742758981038290758835718041736244155132078857421875) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((212523067324601395752901385314114932931949966900727930971369375085923714838281893093561286312218898134880558876591451951388308201507035 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (983525399498435223291896880399384447113276102978162775830108354133860745871440172169328752013742758981038290758835718041736244155132078857421875 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (3340020103580632279801383019106889117156947177390393805223000392941593437746424058679809487974267649331738604738260197491587902397822377516929835796056591966705 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G006082F03AtanDown * q11EdgeS004G006082F03AtanH0) - ((q11EdgeS004G006082F03AtanDown * q11EdgeS004G006082F03AtanP6) / (13 : Rat))) = N3.frac (3340020103580632279801383019106889117156947177390393805223000392941593437746424058679809487974267649331738604738260197491587902397822377516929835796056591966705) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((212523067324601395752901385314114932931949966900727930971369375085923714838281893093561286312218898134880558876591451951388308201507035 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (983525399498435223291896880399384447113276102978162775830108354133860745871440172169328752013742758981038290758835718041736244155132078857421875 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (3340020103581995446005087850326371686233180724234092805901728126548893967925253589673587304052894338982029652202207916562579648703028223951328848857352978685455 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G006082F03AtanDown * q11EdgeS004G006082F03AtanH0) + ((q11EdgeS004G006082F03AtanDown * q11EdgeS004G006082F03AtanP6) / (13 : Rat))) = N3.frac (3340020103581995446005087850326371686233180724234092805901728126548893967925253589673587304052894338982029652202207916562579648703028223951328848857352978685455) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((29806304249 : Int) * 1099511627776 - (119225216995 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G006082F03AtanUp - q11EdgeS004G006082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((3340020103581995446005087850326371686233180724234092805901728126548893967925253589673587304052894338982029652202207916562579648703028223951328848857352978685455 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (3340020103610119278694884624338888495676387359482581926568996851646984112974518563668614572524558176664528651370386797385052400968693314764223557019677346881039 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G006082F03AtanDown * q11EdgeS004G006082F03AtanH0) + ((q11EdgeS004G006082F03AtanDown * q11EdgeS004G006082F03AtanP6) / (13 : Rat))) + (q11EdgeS004G006082F03AtanUp - q11EdgeS004G006082F03AtanDown)) = N3.frac (3340020103610119278694884624338888495676387359482581926568996851646984112974518563668614572524558176664528651370386797385052400968693314764223557019677346881039) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G006082F03AtanSeries.lo = N3.frac (3340020103580632279801383019106889117156947177390393805223000392941593437746424058679809487974267649331738604738260197491587902397822377516929835796056591966705) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_23edb5c7437b3441
  have hBridge52 : q11EdgeS004G006082F03AtanSeries.hi = N3.frac (3340020103610119278694884624338888495676387359482581926568996851646984112974518563668614572524558176664528651370386797385052400968693314764223557019677346881039) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7ad936134e63141f
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (3340020103580632279801383019106889117156947177390393805223000392941593437746424058679809487974267649331738604738260197491587902397822377516929835796056591966705 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (3340020103580632279801383019106889117156947177390393805223000392941593437746424058679809487974267649331738604738260197491587902397822377516929835796056591966705 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G006082F03AtanDown * q11EdgeS004G006082F03AtanH0) - ((q11EdgeS004G006082F03AtanDown * q11EdgeS004G006082F03AtanP6) / (13 : Rat))) = q11EdgeS004G006082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (3340020103610119278694884624338888495676387359482581926568996851646984112974518563668614572524558176664528651370386797385052400968693314764223557019677346881039 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (3340020103610119278694884624338888495676387359482581926568996851646984112974518563668614572524558176664528651370386797385052400968693314764223557019677346881039 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G006082F03AtanDown * q11EdgeS004G006082F03AtanH0) + ((q11EdgeS004G006082F03AtanDown * q11EdgeS004G006082F03AtanP6) / (13 : Rat))) + (q11EdgeS004G006082F03AtanUp - q11EdgeS004G006082F03AtanDown)) = q11EdgeS004G006082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_324bf634b9eea71a : q11EdgeS004G006082F03AtanShifted.lo = N3.frac (3340020103580632279801383019106889117156947177390393805223000392941593437746424058679809487974267649331738604738260197491587902397822377516929835796056591966705) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G006082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_79730c45e3121e0b : q11EdgeS004G006082F03AtanShifted.hi = N3.frac (3340020103610119278694884624338888495676387359482581926568996851646984112974518563668614572524558176664528651370386797385052400968693314764223557019677346881039) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G006082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082F03AtanShifted_exact : atanS q11EdgeS004G006082F03AtanReduced = q11EdgeS004G006082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G006082F03AtanReduced q11EdgeS004G006082F03AtanRatio q11EdgeS004G006082F03AtanIndex q11EdgeS004G006082F03AtanSeries q11EdgeS004G006082F03AtanShifted
    q11EdgeS004G006082F03AtanIndex_exact q11EdgeS004G006082F03AtanRatio_exact q11EdgeS004G006082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G006082F03AtanSeries.lo = N3.frac (3340020103580632279801383019106889117156947177390393805223000392941593437746424058679809487974267649331738604738260197491587902397822377516929835796056591966705) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_23edb5c7437b3441
  have hBridge5 : q11EdgeS004G006082F03AtanSeries.hi = N3.frac (3340020103610119278694884624338888495676387359482581926568996851646984112974518563668614572524558176664528651370386797385052400968693314764223557019677346881039) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7ad936134e63141f
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (3340020103580632279801383019106889117156947177390393805223000392941593437746424058679809487974267649331738604738260197491587902397822377516929835796056591966705 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (3340020103580632279801383019106889117156947177390393805223000392941593437746424058679809487974267649331738604738260197491587902397822377516929835796056591966705 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS004G006082F03AtanSeries.lo) = N3.frac (3340020103580632279801383019106889117156947177390393805223000392941593437746424058679809487974267649331738604738260197491587902397822377516929835796056591966705) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (3340020103610119278694884624338888495676387359482581926568996851646984112974518563668614572524558176664528651370386797385052400968693314764223557019677346881039 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (3340020103610119278694884624338888495676387359482581926568996851646984112974518563668614572524558176664528651370386797385052400968693314764223557019677346881039 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS004G006082F03AtanSeries.hi) = N3.frac (3340020103610119278694884624338888495676387359482581926568996851646984112974518563668614572524558176664528651370386797385052400968693314764223557019677346881039) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS004G006082F03AtanShifted.lo = N3.frac (3340020103580632279801383019106889117156947177390393805223000392941593437746424058679809487974267649331738604738260197491587902397822377516929835796056591966705) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_324bf634b9eea71a
  have hBridge17 : q11EdgeS004G006082F03AtanShifted.hi = N3.frac (3340020103610119278694884624338888495676387359482581926568996851646984112974518563668614572524558176664528651370386797385052400968693314764223557019677346881039) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_79730c45e3121e0b
  have hInt18 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (3340020103580632279801383019106889117156947177390393805223000392941593437746424058679809487974267649331738604738260197491587902397822377516929835796056591966705 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (3340020103580632279801383019106889117156947177390393805223000392941593437746424058679809487974267649331738604738260197491587902397822377516929835796056591966705 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS004G006082F03AtanSeries.lo) = q11EdgeS004G006082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (3340020103610119278694884624338888495676387359482581926568996851646984112974518563668614572524558176664528651370386797385052400968693314764223557019677346881039 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (3340020103610119278694884624338888495676387359482581926568996851646984112974518563668614572524558176664528651370386797385052400968693314764223557019677346881039 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS004G006082F03AtanSeries.hi) = q11EdgeS004G006082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS004G006082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_f68a2703d91e3385 : q11EdgeS004G006082F03AtanPositive.lo = N3.frac (4313745456782748105906656883194569359690674450408972331825111544637598828998397529268534527578940962055250036966768533254961835736381031854913228282243627592025631559954593057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G006082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_528449191c5e043e : q11EdgeS004G006082F03AtanPositive.hi = N3.frac (4313745456785560205272665070539338936318894058986652805160563368373109490248624628520120629196598073773115064979895308053158690780191453309575055483928996418377054685430155999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G006082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082F03AtanPositive_exact : atanP q11EdgeS004G006082F03AtanMagnitude = q11EdgeS004G006082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G006082F03AtanMagnitude q11EdgeS004G006082F03AtanReduced q11EdgeS004G006082F03AtanShifted q11EdgeS004G006082F03AtanPositive
    q11EdgeS004G006082F03AtanReduced_exact q11EdgeS004G006082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G006082F03AtanMagnitude = N3.frac (2581088535583262333887) (279879569225000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (279879569225000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 279879569224999999999 rfl
  have hInt7 : (1 : Int) * 279879569225000000000 < (2581088535583262333887 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2301208966358262333886 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G006082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G006082F03AtanShifted.lo = N3.frac (3340020103580632279801383019106889117156947177390393805223000392941593437746424058679809487974267649331738604738260197491587902397822377516929835796056591966705) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_324bf634b9eea71a
  have hBridge24 : q11EdgeS004G006082F03AtanShifted.hi = N3.frac (3340020103610119278694884624338888495676387359482581926568996851646984112974518563668614572524558176664528651370386797385052400968693314764223557019677346881039) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_79730c45e3121e0b
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (3340020103610119278694884624338888495676387359482581926568996851646984112974518563668614572524558176664528651370386797385052400968693314764223557019677346881039 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4313745456782748105906656883194569359690674450408972331825111544637598828998397529268534527578940962055250036966768533254961835736381031854913228282243627592025631559954593057 : Int) * 100000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G006082F03AtanShifted.hi) = N3.frac (4313745456782748105906656883194569359690674450408972331825111544637598828998397529268534527578940962055250036966768533254961835736381031854913228282243627592025631559954593057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (3340020103580632279801383019106889117156947177390393805223000392941593437746424058679809487974267649331738604738260197491587902397822377516929835796056591966705 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4313745456785560205272665070539338936318894058986652805160563368373109490248624628520120629196598073773115064979895308053158690780191453309575055483928996418377054685430155999 : Int) * 200000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G006082F03AtanShifted.lo) = N3.frac (4313745456785560205272665070539338936318894058986652805160563368373109490248624628520120629196598073773115064979895308053158690780191453309575055483928996418377054685430155999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G006082F03AtanPositive.lo = N3.frac (4313745456782748105906656883194569359690674450408972331825111544637598828998397529268534527578940962055250036966768533254961835736381031854913228282243627592025631559954593057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f68a2703d91e3385
  have hBridge46 : q11EdgeS004G006082F03AtanPositive.hi = N3.frac (4313745456785560205272665070539338936318894058986652805160563368373109490248624628520120629196598073773115064979895308053158690780191453309575055483928996418377054685430155999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_528449191c5e043e
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4313745456782748105906656883194569359690674450408972331825111544637598828998397529268534527578940962055250036966768533254961835736381031854913228282243627592025631559954593057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4313745456782748105906656883194569359690674450408972331825111544637598828998397529268534527578940962055250036966768533254961835736381031854913228282243627592025631559954593057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G006082F03AtanShifted.hi) = q11EdgeS004G006082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4313745456785560205272665070539338936318894058986652805160563368373109490248624628520120629196598073773115064979895308053158690780191453309575055483928996418377054685430155999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4313745456785560205272665070539338936318894058986652805160563368373109490248624628520120629196598073773115064979895308053158690780191453309575055483928996418377054685430155999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G006082F03AtanShifted.lo) = q11EdgeS004G006082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G006082F03AtanValue_exact : atanI q11EdgeS004G006082F03AtanArgument = q11EdgeS004G006082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G006082F03AtanArgument q11EdgeS004G006082F03AtanMagnitude q11EdgeS004G006082F03AtanPositive q11EdgeS004G006082F03AtanValue
    q11EdgeS004G006082F03AtanMagnitude_exact q11EdgeS004G006082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G006082F03AtanArgument = N3.frac (2581088535583262333887) (279879569225000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (279879569225000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 279879569224999999999 rfl
  have hInt7 : (0 : Int) * 279879569225000000000 ≤ (2581088535583262333887 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2581088535583262333887 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G006082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G006082F03AtanPositive.lo = N3.frac (4313745456782748105906656883194569359690674450408972331825111544637598828998397529268534527578940962055250036966768533254961835736381031854913228282243627592025631559954593057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f68a2703d91e3385
  have hBridge10 : q11EdgeS004G006082F03AtanPositive.hi = N3.frac (4313745456785560205272665070539338936318894058986652805160563368373109490248624628520120629196598073773115064979895308053158690780191453309575055483928996418377054685430155999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_528449191c5e043e
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1608347626720 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4313745456782748105906656883194569359690674450408972331825111544637598828998397529268534527578940962055250036966768533254961835736381031854913228282243627592025631559954593057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 972379845894281619141944211502460743610943108818941844470617009932211156996713518107018276603325304001272680504032485036295188545779940913971834900047345600112748749737951232 rfl
  have hInt13 : (4313745456782748105906656883194569359690674450408972331825111544637598828998397529268534527578940962055250036966768533254961835736381031854913228282243627592025631559954593057 : Int) * 1099511627776 < ((1608347626720 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1976617752759352591552938386369523332621029710461255224374880183585595780184257788387319749573081751175961133226486382935908637876408209687771835605221492799887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS004G006082F03AtanPositive.lo) = N3.frac (1608347626720) 1099511627776 := root129_rdn_cert (1608347626720 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1608347626722 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4313745456785560205272665070539338936318894058986652805160563368373109490248624628520120629196598073773115064979895308053158690780191453309575055483928996418377054685430155999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1115318198628167079237822131766584071425999669011543579484279862253729367593888151060997938759378859000898120587911615968003649291411200447743093259358430905878453218101428223 rfl
  have hInt17 : (4313745456785560205272665070539338936318894058986652805160563368373109490248624628520120629196598073773115064979895308053158690780191453309575055483928996418377054685430155999 : Int) * 1099511627776 ≤ (1608347626722 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1833679400025467131457060466105400004805973150268653489361217331264077569587083155433340087417028196176335693142607252004200177130776950154000577245910407494121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS004G006082F03AtanPositive.hi) = N3.frac (1608347626722) 1099511627776 := root129_rup_cert (1608347626722 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G006082F03AtanValue.lo = N3.frac (50260863335) (34359738368) := rfl
  have hBridge20 : q11EdgeS004G006082F03AtanValue.hi = N3.frac (804173813361) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1608347626720 : Int) * 34359738368 = (50260863335 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G006082F03AtanPositive.lo) = q11EdgeS004G006082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1608347626722 : Int) * 549755813888 = (804173813361 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G006082F03AtanPositive.hi) = q11EdgeS004G006082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G006082F03 : EV := ⟨⟨((709932691973 : Rat) / 137438953472), ((354966345987 : Rat) / 68719476736)⟩, ⟨((30013022535 : Rat) / 17179869184), ((1920833442241 : Rat) / 1099511627776)⟩, ⟨((50260863335 : Rat) / 34359738368), ((804173813361 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G006082F03AtU_exact : edge q11EdgeS004G006082F03U q11EdgeS004G006082Y = q11EdgeS004G006082F03 := by
  refine q11Edge082_exact q11EdgeS004G006082F03U q11EdgeS004G006082Y q11EdgeS004G006082F03LogArgument q11EdgeS004G006082F03AtanArgument q11EdgeS004G006082F03LogValue q11EdgeS004G006082F03AtanValue q11EdgeS004G006082F03
    q11EdgeS004G006082F03LogArgument_exact q11EdgeS004G006082F03AtanArgument_exact q11EdgeS004G006082F03LogValue_exact q11EdgeS004G006082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G006082F03U = N3.frac (7743265606749787001661) (1357548392963695445000) := rfl
  have hBridge5 : q11EdgeS004G006082Y = N3.frac (167927741535000000) (271509678592739089) := rfl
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
  have hInt17 : 0 < (1357548392963695445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1357548392963695444999 rfl
  have hInt18 : (0 : Int) * 1357548392963695445000 ≤ (7743265606749787001661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7743265606749787001661 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G006082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (271509678592739089 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 271509678592739088 rfl
  have hInt22 : (0 : Int) * 271509678592739089 ≤ (167927741535000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 167927741535000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G006082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G006082F03LogValue.lo = N3.frac (30013022535) (8589934592) := rfl
  have hBridge25 : q11EdgeS004G006082F03LogValue.hi = N3.frac (1920833442241) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (30013022535 : Int) * (17179869184 : Int) = (30013022535 : Int) * 2 * 8589934592 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082F03LogValue.lo) = N3.frac (30013022535) (17179869184) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1920833442241 : Int) * (1099511627776 : Int) = (1920833442241 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082F03LogValue.hi) = N3.frac (1920833442241) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G006082F03AtanValue.lo = N3.frac (50260863335) (34359738368) := rfl
  have hBridge37 : q11EdgeS004G006082F03AtanValue.hi = N3.frac (804173813361) (549755813888) := rfl
  have hInt38 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((30013022535 : Int) * 1 - (1 : Int) * 17179869184) * (17179869184 : Int) = (12833153351 : Int) * 17179869184 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082F03LogValue.lo) - (1 : Rat)) = N3.frac (12833153351) (17179869184) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1357548392963695445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (23322503802065713806316666880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (7743265606749787001661 : Int) * (12833153351 : Int) * (23322503802065713806316666880000 : Int) = (99370514968944077278902104716011 : Int) * 1357548392963695445000 * 17179869184 := rfl
  have hBridge47 : (q11EdgeS004G006082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082F03LogValue.lo) - (1 : Rat))) = N3.frac (99370514968944077278902104716011) (23322503802065713806316666880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (271509678592739089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (145765648762910711289479168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (167927741535000000 : Int) * (50260863335 : Int) * (145765648762910711289479168 : Int) = (131878019803841220612890625 : Int) * 271509678592739089 * 34359738368 := rfl
  have hBridge52 : (q11EdgeS004G006082Y * q11EdgeS004G006082F03AtanValue.lo) = N3.frac (131878019803841220612890625) (145765648762910711289479168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (23322503802065713806316666880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (145765648762910711289479168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (23322503802065713806316666880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((99370514968944077278902104716011 : Int) * 145765648762910711289479168 + (131878019803841220612890625 : Int) * 23322503802065713806316666880000) * (23322503802065713806316666880000 : Int) = (120470998137558672576964604716011 : Int) * 23322503802065713806316666880000 * 145765648762910711289479168 := rfl
  have hBridge57 : ((q11EdgeS004G006082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G006082Y * q11EdgeS004G006082F03AtanValue.lo)) = N3.frac (120470998137558672576964604716011) (23322503802065713806316666880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1920833442241 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (821321814465 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082F03LogValue.hi) - (1 : Rat)) = N3.frac (821321814465) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1357548392963695445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (298528048666441136720853336064000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (7743265606749787001661 : Int) * (821321814465 : Int) * (298528048666441136720853336064000 : Int) = (1271942591604032842291296897765273 : Int) * 1357548392963695445000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G006082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082F03LogValue.hi) - (1 : Rat))) = N3.frac (1271942591604032842291296897765273) (298528048666441136720853336064000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (271509678592739089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2332250380206571380631666688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (167927741535000000 : Int) * (804173813361 : Int) * (2332250380206571380631666688 : Int) = (2110048316864083400767734375 : Int) * 271509678592739089 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G006082Y * q11EdgeS004G006082F03AtanValue.hi) = N3.frac (2110048316864083400767734375) (2332250380206571380631666688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (298528048666441136720853336064000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2332250380206571380631666688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (298528048666441136720853336064000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((1271942591604032842291296897765273 : Int) * 2332250380206571380631666688 + (2110048316864083400767734375 : Int) * 298528048666441136720853336064000) * (298528048666441136720853336064000 : Int) = (1542028776162635517589566897765273 : Int) * 298528048666441136720853336064000 * 2332250380206571380631666688 := rfl
  have hBridge77 : ((q11EdgeS004G006082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G006082Y * q11EdgeS004G006082F03AtanValue.hi)) = N3.frac (1542028776162635517589566897765273) (298528048666441136720853336064000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (23322503802065713806316666880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5679461535784 : Int) * 23322503802065713806316666880000 ≤ (120470998137558672576964604716011 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18282361690695973916933185601536 rfl
  have hInt80 : (120470998137558672576964604716011 : Int) * 1099511627776 < ((5679461535784 : Int)+1) * 23322503802065713806316666880000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5040142111369739889383481278463 rfl
  have hBridge81 : (rdn ((q11EdgeS004G006082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G006082Y * q11EdgeS004G006082F03AtanValue.lo))) = N3.frac (5679461535784) 1099511627776 := root129_rdn_cert (5679461535784 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (298528048666441136720853336064000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5679461535792 : Int)-1) * 298528048666441136720853336064000 < (1542028776162635517589566897765273 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 216357012179485938630605928398847 rfl
  have hInt84 : (1542028776162635517589566897765273 : Int) * 1099511627776 ≤ (5679461535792 : Int) * 298528048666441136720853336064000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 82171036486955198090247407665152 rfl
  have hBridge85 : (rup ((q11EdgeS004G006082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G006082Y * q11EdgeS004G006082F03AtanValue.hi))) = N3.frac (5679461535792) 1099511627776 := root129_rup_cert (5679461535792 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G006082F03.g.lo = N3.frac (709932691973) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5679461535784 : Int) * 137438953472 = (709932691973 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G006082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G006082Y * q11EdgeS004G006082F03AtanValue.lo))) = q11EdgeS004G006082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G006082F03.g.hi = N3.frac (354966345987) (68719476736) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5679461535792 : Int) * 68719476736 = (354966345987 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G006082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G006082Y * q11EdgeS004G006082F03AtanValue.hi))) = q11EdgeS004G006082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G006082F03.l.lo = N3.frac (30013022535) (17179869184) := rfl
  have hInt97 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (30013022535 : Int) * 17179869184 = (30013022535 : Int) * 17179869184 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082F03LogValue.lo) = q11EdgeS004G006082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G006082F03.l.hi = N3.frac (1920833442241) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1920833442241 : Int) * 1099511627776 = (1920833442241 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082F03LogValue.hi) = q11EdgeS004G006082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G006082F03.a.lo = N3.frac (50260863335) (34359738368) := rfl
  have hInt107 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (50260863335 : Int) * 34359738368 = (50260863335 : Int) * 34359738368 := rfl
  have hBridge110 : q11EdgeS004G006082F03AtanValue.lo = q11EdgeS004G006082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G006082F03.a.hi = N3.frac (804173813361) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (804173813361 : Int) * 549755813888 = (804173813361 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G006082F03AtanValue.hi = q11EdgeS004G006082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G006082F03_exact : edge (q11EdgeS004G006082X + frequencyEdge 3) q11EdgeS004G006082Y = q11EdgeS004G006082F03 := by
  rw [q11EdgeS004G006082F03U_exact]
  exact q11EdgeS004G006082F03AtU_exact

end Li2Lean.P0.Q11Data
end
