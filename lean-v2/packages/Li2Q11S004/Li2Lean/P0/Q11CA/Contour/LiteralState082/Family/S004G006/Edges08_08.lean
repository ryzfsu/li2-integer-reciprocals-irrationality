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
def q11EdgeS004G006082P08U : Rat := ((1294910740172233637911 : Rat) / 1357548392963695445000)
def q11EdgeS004G006082P08LogArgument : Rat := ((2381786984439546078975739554308057456443921 : Rat) / 1842937639238312068403657790713748025000000)
def q11EdgeS004G006082P08AtanArgument : Rat := ((1294910740172233637911 : Rat) / 839638707675000000000)
theorem q11EdgeS004G006082P08U_exact : q11EdgeS004G006082X - pinnedEdge 8 = q11EdgeS004G006082P08U := by
  have hBridge1 : q11EdgeS004G006082X = N3.frac (2991846231376852944161) (1357548392963695445000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1357548392963695445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1357548392963695445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((2991846231376852944161 : Int) * 32 - (40 : Int) * 1357548392963695445000) * (1357548392963695445000 : Int) = (1294910740172233637911 : Int) * 1357548392963695445000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G006082X - pinnedEdge 8) = N3.frac (1294910740172233637911) (1357548392963695445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G006082P08U = N3.frac (1294910740172233637911) (1357548392963695445000) := rfl
  have hInt9 : (1357548392963695445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1357548392963695445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1294910740172233637911 : Int) * 1357548392963695445000 = (1294910740172233637911 : Int) * 1357548392963695445000 := rfl
  have hBridge12 : (q11EdgeS004G006082X - pinnedEdge 8) = q11EdgeS004G006082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G006082P08LogArgument_exact : q11EdgeS004G006082P08U ^ 2 + q11EdgeS004G006082Y ^ 2 = q11EdgeS004G006082P08LogArgument := by
  have hBridge1 : q11EdgeS004G006082P08U = N3.frac (1294910740172233637911) (1357548392963695445000) := rfl
  have hInt2 : (1357548392963695445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1357548392963695445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1842937639238312068403657790713748025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1294910740172233637911 : Int) * (1294910740172233637911 : Int) * (1842937639238312068403657790713748025000000 : Int) = (1676793825013401975070114554308057456443921 : Int) * 1357548392963695445000 * 1357548392963695445000 := rfl
  have hBridge6 : (q11EdgeS004G006082P08U * q11EdgeS004G006082P08U) = N3.frac (1676793825013401975070114554308057456443921) (1842937639238312068403657790713748025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P08U ^ 2) = (q11EdgeS004G006082P08U * q11EdgeS004G006082P08U) := pow_two q11EdgeS004G006082P08U
  have hBridge8 : (q11EdgeS004G006082P08U ^ 2) = N3.frac (1676793825013401975070114554308057456443921) (1842937639238312068403657790713748025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1676793825013401975070114554308057456443921 : Int) * 73717505569532482736146311628549921 + (28199726377045764156225000000000000 : Int) * 1842937639238312068403657790713748025000000) * (1842937639238312068403657790713748025000000 : Int) = (2381786984439546078975739554308057456443921 : Int) * 1842937639238312068403657790713748025000000 * 73717505569532482736146311628549921 := rfl
  have hBridge21 : ((q11EdgeS004G006082P08U ^ 2) + (q11EdgeS004G006082Y ^ 2)) = N3.frac (2381786984439546078975739554308057456443921) (1842937639238312068403657790713748025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G006082P08LogArgument = N3.frac (2381786984439546078975739554308057456443921) (1842937639238312068403657790713748025000000) := rfl
  have hInt23 : (1842937639238312068403657790713748025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1842937639238312068403657790713748025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2381786984439546078975739554308057456443921 : Int) * 1842937639238312068403657790713748025000000 = (2381786984439546078975739554308057456443921 : Int) * 1842937639238312068403657790713748025000000 := rfl
  have hBridge26 : ((q11EdgeS004G006082P08U ^ 2) + (q11EdgeS004G006082Y ^ 2)) = q11EdgeS004G006082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G006082P08AtanArgument_exact : q11EdgeS004G006082P08U / q11EdgeS004G006082Y = q11EdgeS004G006082P08AtanArgument := by
  have hBridge1 : q11EdgeS004G006082P08U = N3.frac (1294910740172233637911) (1357548392963695445000) := rfl
  have hBridge2 : q11EdgeS004G006082Y = N3.frac (167927741535000000) (271509678592739089) := rfl
  have hInt3 : (1357548392963695445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (271509678592739089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (839638707675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (167927741535000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1294910740172233637911 : Int) * 271509678592739089 * (839638707675000000000 : Int) = (1294910740172233637911 : Int) * 1357548392963695445000 * (167927741535000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G006082P08U / q11EdgeS004G006082Y) = N3.frac (1294910740172233637911) (839638707675000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G006082P08AtanArgument = N3.frac (1294910740172233637911) (839638707675000000000) := rfl
  have hInt10 : (839638707675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (839638707675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1294910740172233637911 : Int) * 839638707675000000000 = (1294910740172233637911 : Int) * 839638707675000000000 := rfl
  have hBridge13 : (q11EdgeS004G006082P08U / q11EdgeS004G006082Y) = q11EdgeS004G006082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G006082P08LogK : Int := 0
def q11EdgeS004G006082P08LogDown : Rat := ((1420993542331 : Rat) / 1099511627776)
def q11EdgeS004G006082P08LogUp : Rat := ((355248385583 : Rat) / 274877906944)
def q11EdgeS004G006082P08LogY : Rat := ((321481914555 : Rat) / 2520505170107)
theorem q11EdgeS004G006082P08LogK_exact : logRed q11EdgeS004G006082P08LogArgument = q11EdgeS004G006082P08LogK := by
  have hBridge1 : q11EdgeS004G006082P08LogArgument = N3.frac (2381786984439546078975739554308057456443921) (1842937639238312068403657790713748025000000) := rfl
  have hInt2 : (1842937639238312068403657790713748025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-802665870488382928289017656794160566005519 : Int) * 2381786984439546078975739554308057456443921 + (1037354212361308656246037202951210220127736 : Int) * 1842937639238312068403657790713748025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G006082P08LogArgument.num = (2381786984439546078975739554308057456443921 : Int) ∧ q11EdgeS004G006082P08LogArgument.den = (1842937639238312068403657790713748025000000 : Nat) := N3.canonical hInt2 (-802665870488382928289017656794160566005519) (1037354212361308656246037202951210220127736) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 2381786984439546078975739554308057456443921 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (2381786984439546078975739554308057456443921 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 2381786984439546078975739554308057456443921 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1842937639238312068403657790713748025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1842937639238312068403657790713748025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1842937639238312068403657790713748025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (1842937639238312068403657790713748025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1842937639238312068403657790713748025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2381786984439546078975739554308057456443921 : Int) * 1 * (1842937639238312068403657790713748025000000 : Int) = (2381786984439546078975739554308057456443921 : Int) * 1842937639238312068403657790713748025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS004G006082P08LogArgument / pow2z (0 : Int)) = N3.frac (2381786984439546078975739554308057456443921) (1842937639238312068403657790713748025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1842937639238312068403657790713748025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1842937639238312068403657790713748024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (2381786984439546078975739554308057456443921 : Int) * 3 ≤ (4 : Int) * 1842937639238312068403657790713748025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 226389603634610036687412499930819730668237 rfl
  have hBridge42 : (q11EdgeS004G006082P08LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1842937639238312068403657790713748025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1842937639238312068403657790713748024999999 rfl
  have hInt45 : (2 : Int) * 1842937639238312068403657790713748025000000 ≤ (2381786984439546078975739554308057456443921 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3459485674842014100119903081496676319331763 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G006082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (140 : Int) - 140 = 0 := rfl
  have he : (Nat.log2 q11EdgeS004G006082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G006082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2381786984439546078975739554308057456443921 : Int) - (Nat.log2 1842937639238312068403657790713748025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G006082P08LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS004G006082P08LogDown_exact : rdn (q11EdgeS004G006082P08LogArgument / pow2z q11EdgeS004G006082P08LogK) = q11EdgeS004G006082P08LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G006082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS004G006082P08LogK]
  have hBridge8 : pow2z q11EdgeS004G006082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082P08LogArgument = N3.frac (2381786984439546078975739554308057456443921) (1842937639238312068403657790713748025000000) := rfl
  have hInt10 : (1842937639238312068403657790713748025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1842937639238312068403657790713748025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2381786984439546078975739554308057456443921 : Int) * 1 * (1842937639238312068403657790713748025000000 : Int) = (2381786984439546078975739554308057456443921 : Int) * 1842937639238312068403657790713748025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS004G006082P08LogArgument / pow2z q11EdgeS004G006082P08LogK) = N3.frac (2381786984439546078975739554308057456443921) (1842937639238312068403657790713748025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1842937639238312068403657790713748025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1420993542331 : Int) * 1842937639238312068403657790713748025000000 ≤ (2381786984439546078975739554308057456443921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 436085591032383746846764420684652894949696 rfl
  have hInt18 : (2381786984439546078975739554308057456443921 : Int) * 1099511627776 < ((1420993542331 : Int)+1) * 1842937639238312068403657790713748025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1406852048205928321556893370029095130050303 rfl
  have hBridge19 : (rdn (q11EdgeS004G006082P08LogArgument / pow2z q11EdgeS004G006082P08LogK)) = N3.frac (1420993542331) 1099511627776 := root129_rdn_cert (1420993542331 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G006082P08LogDown = N3.frac (1420993542331) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1420993542331 : Int) * 1099511627776 = (1420993542331 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G006082P08LogArgument / pow2z q11EdgeS004G006082P08LogK)) = q11EdgeS004G006082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G006082P08LogUp_exact : rup (q11EdgeS004G006082P08LogArgument / pow2z q11EdgeS004G006082P08LogK) = q11EdgeS004G006082P08LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G006082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS004G006082P08LogK]
  have hBridge8 : pow2z q11EdgeS004G006082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082P08LogArgument = N3.frac (2381786984439546078975739554308057456443921) (1842937639238312068403657790713748025000000) := rfl
  have hInt10 : (1842937639238312068403657790713748025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1842937639238312068403657790713748025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2381786984439546078975739554308057456443921 : Int) * 1 * (1842937639238312068403657790713748025000000 : Int) = (2381786984439546078975739554308057456443921 : Int) * 1842937639238312068403657790713748025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS004G006082P08LogArgument / pow2z q11EdgeS004G006082P08LogK) = N3.frac (2381786984439546078975739554308057456443921) (1842937639238312068403657790713748025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1842937639238312068403657790713748025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1420993542332 : Int)-1) * 1842937639238312068403657790713748025000000 < (2381786984439546078975739554308057456443921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 436085591032383746846764420684652894949695 rfl
  have hInt18 : (2381786984439546078975739554308057456443921 : Int) * 1099511627776 ≤ (1420993542332 : Int) * 1842937639238312068403657790713748025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1406852048205928321556893370029095130050304 rfl
  have hBridge19 : (rup (q11EdgeS004G006082P08LogArgument / pow2z q11EdgeS004G006082P08LogK)) = N3.frac (1420993542332) 1099511627776 := root129_rup_cert (1420993542332 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G006082P08LogUp = N3.frac (355248385583) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1420993542332 : Int) * 274877906944 = (355248385583 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G006082P08LogArgument / pow2z q11EdgeS004G006082P08LogK)) = q11EdgeS004G006082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G006082P08LogY_exact : logCoordinate q11EdgeS004G006082P08LogDown = q11EdgeS004G006082P08LogY := by
  have hBridge1 : q11EdgeS004G006082P08LogDown = N3.frac (1420993542331) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1420993542331 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (321481914555 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G006082P08LogDown - (1 : Rat)) = N3.frac (321481914555) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1420993542331 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2520505170107 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G006082P08LogDown + (1 : Rat)) = N3.frac (2520505170107) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2520505170107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2520505170107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (321481914555 : Int) * 1099511627776 * (2520505170107 : Int) = (321481914555 : Int) * 1099511627776 * (2520505170107 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G006082P08LogDown - (1 : Rat)) / (q11EdgeS004G006082P08LogDown + (1 : Rat))) = N3.frac (321481914555) (2520505170107) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G006082P08LogDown = ((q11EdgeS004G006082P08LogDown - (1 : Rat)) / (q11EdgeS004G006082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G006082P08LogDown = N3.frac (321481914555) (2520505170107) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G006082P08LogY = N3.frac (321481914555) (2520505170107) := rfl
  have hInt23 : (2520505170107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2520505170107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (321481914555 : Int) * 2520505170107 = (321481914555 : Int) * 2520505170107 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G006082P08LogDown = q11EdgeS004G006082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G006082P08LogH0 : Rat := ((801195451831124546287972296913048723483464971948713923469617263259888033044848239930319871057216651511791472421150205529865148 : Rat) / 796831788343269118380934386054079921337208155126965334864730570732248788349846766793889454464782602192542372606347040069283173)
def q11EdgeS004G006082P08LogH1 : Rat := ((126665812822545361903554658927481947779238319744040305905238009218786066235441023025425349522070539597 : Rat) / 376281373622298684956296549436770624979270985475909686456778430583025552504648703991453710497888615431)
def q11EdgeS004G006082P08LogH2 : Rat := ((19975501278530083834093669199893749763343820831388430131599071143427066001248 : Rat) / 98715712655452387087824011198770580588978224610438128220558279071705994361865)
def q11EdgeS004G006082P08LogH3 : Rat := ((449651379592378921313853076553897114364188928035911 : Rat) / 3107714367447400977527607049574201482529579764609277)
def q11EdgeS004G006082P08LogH4 : Rat := ((70812565030370821957938164 : Rat) / 628941684941075583632753451)
def q11EdgeS004G006082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G006082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G006082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G006082P08LogP1 : Rat := ((103350621385948320848025 : Rat) / 6352946312536117006391449)
def q11EdgeS004G006082P08LogP2 : Rat := ((10681350940861638416057367112460048855146400625 : Rat) / 40359926849966246461397494150314304967916620319601)
def q11EdgeS004G006082P08LogP3 : Rat := ((1103924256979434065391006593446715665323975218814147730651226390015625 : Rat) / 256404448455720485942400029087715793737605778208930203170281244342093491849)
def q11EdgeS004G006082P08LogP4 : Rat := ((114091257921845808211331359361226305574552292010174595057861775631224003904826501893000390625 : Rat) / 1628923695334626341802149564661344696879960976086189118860512686506604123396747636326639439384799201)
def q11EdgeS004G006082P08LogP5 : Rat := ((11791402400927263163263315204135736619861582974833912355989560744840033864701319998309230132807142913874156259765625 : Rat) / 10348464783678819719232914104598440536846859157493056296944552866652581666881126841479083824217955872630420423459052468432249)
def q11EdgeS004G006082P08LogP6 : Rat := ((1218648765147595580834935693971874712648153010877376842586963827551381478274918390812529357500717795201122140281227327615282924687744140625 : Rat) / 65743241187882223488386839814416645876199045759593264929009299980738406511152414910495839727283272297639077846004698612672577523731117477441829438801)
theorem q11EdgeS004G006082P08LogH6_exact : hsum (q11EdgeS004G006082P08LogY ^ 2) 6 0 = q11EdgeS004G006082P08LogH6 := by
  have hBridge1 : q11EdgeS004G006082P08LogY = N3.frac (321481914555) (2520505170107) := rfl
  have hInt2 : (2520505170107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2520505170107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6352946312536117006391449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (321481914555 : Int) * (321481914555 : Int) * (6352946312536117006391449 : Int) = (103350621385948320848025 : Int) * 2520505170107 * 2520505170107 := rfl
  have hBridge6 : (q11EdgeS004G006082P08LogY * q11EdgeS004G006082P08LogY) = N3.frac (103350621385948320848025) (6352946312536117006391449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P08LogY ^ 2) = (q11EdgeS004G006082P08LogY * q11EdgeS004G006082P08LogY) := pow_two q11EdgeS004G006082P08LogY
  have hBridge8 : (q11EdgeS004G006082P08LogY ^ 2) = N3.frac (103350621385948320848025) (6352946312536117006391449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G006082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G006082P08LogH5_exact : hsum (q11EdgeS004G006082P08LogY ^ 2) 5 1 = q11EdgeS004G006082P08LogH5 := by
  have hBridge1 : q11EdgeS004G006082P08LogY = N3.frac (321481914555) (2520505170107) := rfl
  have hInt2 : (2520505170107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2520505170107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6352946312536117006391449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (321481914555 : Int) * (321481914555 : Int) * (6352946312536117006391449 : Int) = (103350621385948320848025 : Int) * 2520505170107 * 2520505170107 := rfl
  have hBridge6 : (q11EdgeS004G006082P08LogY * q11EdgeS004G006082P08LogY) = N3.frac (103350621385948320848025) (6352946312536117006391449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P08LogY ^ 2) = (q11EdgeS004G006082P08LogY * q11EdgeS004G006082P08LogY) := pow_two q11EdgeS004G006082P08LogY
  have hBridge8 : (q11EdgeS004G006082P08LogY ^ 2) = N3.frac (103350621385948320848025) (6352946312536117006391449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G006082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (6352946312536117006391449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (103350621385948320848025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6352946312536117006391449 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G006082P08LogY ^ 2) * q11EdgeS004G006082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G006082P08LogY ^ 2) * q11EdgeS004G006082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G006082P08LogY ^ 2) * q11EdgeS004G006082P08LogH6)) = q11EdgeS004G006082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G006082P08LogY ^ 2) 5 0 q11EdgeS004G006082P08LogH6 q11EdgeS004G006082P08LogH5 q11EdgeS004G006082P08LogH6_exact hBridge32
theorem q11EdgeS004G006082P08LogH4_exact : hsum (q11EdgeS004G006082P08LogY ^ 2) 4 2 = q11EdgeS004G006082P08LogH4 := by
  have hBridge1 : q11EdgeS004G006082P08LogY = N3.frac (321481914555) (2520505170107) := rfl
  have hInt2 : (2520505170107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2520505170107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6352946312536117006391449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (321481914555 : Int) * (321481914555 : Int) * (6352946312536117006391449 : Int) = (103350621385948320848025 : Int) * 2520505170107 * 2520505170107 := rfl
  have hBridge6 : (q11EdgeS004G006082P08LogY * q11EdgeS004G006082P08LogY) = N3.frac (103350621385948320848025) (6352946312536117006391449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P08LogY ^ 2) = (q11EdgeS004G006082P08LogY * q11EdgeS004G006082P08LogY) := pow_two q11EdgeS004G006082P08LogY
  have hBridge8 : (q11EdgeS004G006082P08LogY ^ 2) = N3.frac (103350621385948320848025) (6352946312536117006391449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082P08LogH4 = N3.frac (70812565030370821957938164) (628941684941075583632753451) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G006082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (6352946312536117006391449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (69882409437897287070305939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (103350621385948320848025 : Int) * (1 : Int) * (69882409437897287070305939 : Int) = (103350621385948320848025 : Int) * 6352946312536117006391449 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G006082P08LogY ^ 2) * q11EdgeS004G006082P08LogH5) = N3.frac (103350621385948320848025) (69882409437897287070305939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (69882409437897287070305939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (628941684941075583632753451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 69882409437897287070305939 + (103350621385948320848025 : Int) * 9) * (628941684941075583632753451 : Int) = (70812565030370821957938164 : Int) * 9 * 69882409437897287070305939 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G006082P08LogY ^ 2) * q11EdgeS004G006082P08LogH5)) = N3.frac (70812565030370821957938164) (628941684941075583632753451) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (628941684941075583632753451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (628941684941075583632753451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (70812565030370821957938164 : Int) * 628941684941075583632753451 = (70812565030370821957938164 : Int) * 628941684941075583632753451 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G006082P08LogY ^ 2) * q11EdgeS004G006082P08LogH5)) = q11EdgeS004G006082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G006082P08LogY ^ 2) 4 1 q11EdgeS004G006082P08LogH5 q11EdgeS004G006082P08LogH4 q11EdgeS004G006082P08LogH5_exact hBridge32
theorem q11EdgeS004G006082P08LogH3_exact : hsum (q11EdgeS004G006082P08LogY ^ 2) 3 3 = q11EdgeS004G006082P08LogH3 := by
  have hBridge1 : q11EdgeS004G006082P08LogY = N3.frac (321481914555) (2520505170107) := rfl
  have hInt2 : (2520505170107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2520505170107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6352946312536117006391449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (321481914555 : Int) * (321481914555 : Int) * (6352946312536117006391449 : Int) = (103350621385948320848025 : Int) * 2520505170107 * 2520505170107 := rfl
  have hBridge6 : (q11EdgeS004G006082P08LogY * q11EdgeS004G006082P08LogY) = N3.frac (103350621385948320848025) (6352946312536117006391449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P08LogY ^ 2) = (q11EdgeS004G006082P08LogY * q11EdgeS004G006082P08LogY) := pow_two q11EdgeS004G006082P08LogY
  have hBridge8 : (q11EdgeS004G006082P08LogY ^ 2) = N3.frac (103350621385948320848025) (6352946312536117006391449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082P08LogH3 = N3.frac (449651379592378921313853076553897114364188928035911) (3107714367447400977527607049574201482529579764609277) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G006082P08LogH4 = N3.frac (70812565030370821957938164) (628941684941075583632753451) := rfl
  have hInt19 : (6352946312536117006391449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (628941684941075583632753451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (443959195349628711075372435653457354647082823515611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (103350621385948320848025 : Int) * (70812565030370821957938164 : Int) * (443959195349628711075372435653457354647082823515611 : Int) = (813169177535744319782948700062822816729443502900 : Int) * 6352946312536117006391449 * 628941684941075583632753451 := rfl
  have hBridge23 : ((q11EdgeS004G006082P08LogY ^ 2) * q11EdgeS004G006082P08LogH4) = N3.frac (813169177535744319782948700062822816729443502900) (443959195349628711075372435653457354647082823515611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (443959195349628711075372435653457354647082823515611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3107714367447400977527607049574201482529579764609277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 443959195349628711075372435653457354647082823515611 + (813169177535744319782948700062822816729443502900 : Int) * 7) * (3107714367447400977527607049574201482529579764609277 : Int) = (449651379592378921313853076553897114364188928035911 : Int) * 7 * 443959195349628711075372435653457354647082823515611 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G006082P08LogY ^ 2) * q11EdgeS004G006082P08LogH4)) = N3.frac (449651379592378921313853076553897114364188928035911) (3107714367447400977527607049574201482529579764609277) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3107714367447400977527607049574201482529579764609277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3107714367447400977527607049574201482529579764609277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (449651379592378921313853076553897114364188928035911 : Int) * 3107714367447400977527607049574201482529579764609277 = (449651379592378921313853076553897114364188928035911 : Int) * 3107714367447400977527607049574201482529579764609277 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G006082P08LogY ^ 2) * q11EdgeS004G006082P08LogH4)) = q11EdgeS004G006082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G006082P08LogY ^ 2) 3 2 q11EdgeS004G006082P08LogH4 q11EdgeS004G006082P08LogH3 q11EdgeS004G006082P08LogH4_exact hBridge32
theorem q11EdgeS004G006082P08LogH2_exact : hsum (q11EdgeS004G006082P08LogY ^ 2) 2 4 = q11EdgeS004G006082P08LogH2 := by
  have hBridge1 : q11EdgeS004G006082P08LogY = N3.frac (321481914555) (2520505170107) := rfl
  have hInt2 : (2520505170107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2520505170107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6352946312536117006391449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (321481914555 : Int) * (321481914555 : Int) * (6352946312536117006391449 : Int) = (103350621385948320848025 : Int) * 2520505170107 * 2520505170107 := rfl
  have hBridge6 : (q11EdgeS004G006082P08LogY * q11EdgeS004G006082P08LogY) = N3.frac (103350621385948320848025) (6352946312536117006391449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P08LogY ^ 2) = (q11EdgeS004G006082P08LogY * q11EdgeS004G006082P08LogY) := pow_two q11EdgeS004G006082P08LogY
  have hBridge8 : (q11EdgeS004G006082P08LogY ^ 2) = N3.frac (103350621385948320848025) (6352946312536117006391449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082P08LogH2 = N3.frac (19975501278530083834093669199893749763343820831388430131599071143427066001248) (98715712655452387087824011198770580588978224610438128220558279071705994361865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G006082P08LogH3 = N3.frac (449651379592378921313853076553897114364188928035911) (3107714367447400977527607049574201482529579764609277) := rfl
  have hInt19 : (6352946312536117006391449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3107714367447400977527607049574201482529579764609277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19743142531090477417564802239754116117795644922087625644111655814341198872373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (103350621385948320848025 : Int) * (449651379592378921313853076553897114364188928035911 : Int) * (19743142531090477417564802239754116117795644922087625644111655814341198872373 : Int) = (46471749487921283305773392027926729109635181860160897497483065817173425775 : Int) * 6352946312536117006391449 * 3107714367447400977527607049574201482529579764609277 := rfl
  have hBridge23 : ((q11EdgeS004G006082P08LogY ^ 2) * q11EdgeS004G006082P08LogH3) = N3.frac (46471749487921283305773392027926729109635181860160897497483065817173425775) (19743142531090477417564802239754116117795644922087625644111655814341198872373) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19743142531090477417564802239754116117795644922087625644111655814341198872373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (98715712655452387087824011198770580588978224610438128220558279071705994361865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 19743142531090477417564802239754116117795644922087625644111655814341198872373 + (46471749487921283305773392027926729109635181860160897497483065817173425775 : Int) * 5) * (98715712655452387087824011198770580588978224610438128220558279071705994361865 : Int) = (19975501278530083834093669199893749763343820831388430131599071143427066001248 : Int) * 5 * 19743142531090477417564802239754116117795644922087625644111655814341198872373 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G006082P08LogY ^ 2) * q11EdgeS004G006082P08LogH3)) = N3.frac (19975501278530083834093669199893749763343820831388430131599071143427066001248) (98715712655452387087824011198770580588978224610438128220558279071705994361865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (98715712655452387087824011198770580588978224610438128220558279071705994361865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (98715712655452387087824011198770580588978224610438128220558279071705994361865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19975501278530083834093669199893749763343820831388430131599071143427066001248 : Int) * 98715712655452387087824011198770580588978224610438128220558279071705994361865 = (19975501278530083834093669199893749763343820831388430131599071143427066001248 : Int) * 98715712655452387087824011198770580588978224610438128220558279071705994361865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G006082P08LogY ^ 2) * q11EdgeS004G006082P08LogH3)) = q11EdgeS004G006082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G006082P08LogY ^ 2) 2 3 q11EdgeS004G006082P08LogH3 q11EdgeS004G006082P08LogH2 q11EdgeS004G006082P08LogH3_exact hBridge32
theorem q11EdgeS004G006082P08LogH1_exact : hsum (q11EdgeS004G006082P08LogY ^ 2) 1 5 = q11EdgeS004G006082P08LogH1 := by
  have hBridge1 : q11EdgeS004G006082P08LogY = N3.frac (321481914555) (2520505170107) := rfl
  have hInt2 : (2520505170107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2520505170107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6352946312536117006391449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (321481914555 : Int) * (321481914555 : Int) * (6352946312536117006391449 : Int) = (103350621385948320848025 : Int) * 2520505170107 * 2520505170107 := rfl
  have hBridge6 : (q11EdgeS004G006082P08LogY * q11EdgeS004G006082P08LogY) = N3.frac (103350621385948320848025) (6352946312536117006391449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P08LogY ^ 2) = (q11EdgeS004G006082P08LogY * q11EdgeS004G006082P08LogY) := pow_two q11EdgeS004G006082P08LogY
  have hBridge8 : (q11EdgeS004G006082P08LogY ^ 2) = N3.frac (103350621385948320848025) (6352946312536117006391449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082P08LogH1 = N3.frac (126665812822545361903554658927481947779238319744040305905238009218786066235441023025425349522070539597) (376281373622298684956296549436770624979270985475909686456778430583025552504648703991453710497888615431) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G006082P08LogH2 = N3.frac (19975501278530083834093669199893749763343820831388430131599071143427066001248) (98715712655452387087824011198770580588978224610438128220558279071705994361865) := rfl
  have hInt19 : (6352946312536117006391449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (98715712655452387087824011198770580588978224610438128220558279071705994361865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (125427124540766228318765516478923541659756995158636562152259476861008517501549567997151236832629538477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (103350621385948320848025 : Int) * (19975501278530083834093669199893749763343820831388430131599071143427066001248 : Int) * (125427124540766228318765516478923541659756995158636562152259476861008517501549567997151236832629538477 : Int) = (412896093926377861596380816186135373160441528467914584326177452592516244630485009424704229813667040 : Int) * 6352946312536117006391449 * 98715712655452387087824011198770580588978224610438128220558279071705994361865 := rfl
  have hBridge23 : ((q11EdgeS004G006082P08LogY ^ 2) * q11EdgeS004G006082P08LogH2) = N3.frac (412896093926377861596380816186135373160441528467914584326177452592516244630485009424704229813667040) (125427124540766228318765516478923541659756995158636562152259476861008517501549567997151236832629538477) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (125427124540766228318765516478923541659756995158636562152259476861008517501549567997151236832629538477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (376281373622298684956296549436770624979270985475909686456778430583025552504648703991453710497888615431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 125427124540766228318765516478923541659756995158636562152259476861008517501549567997151236832629538477 + (412896093926377861596380816186135373160441528467914584326177452592516244630485009424704229813667040 : Int) * 3) * (376281373622298684956296549436770624979270985475909686456778430583025552504648703991453710497888615431 : Int) = (126665812822545361903554658927481947779238319744040305905238009218786066235441023025425349522070539597 : Int) * 3 * 125427124540766228318765516478923541659756995158636562152259476861008517501549567997151236832629538477 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G006082P08LogY ^ 2) * q11EdgeS004G006082P08LogH2)) = N3.frac (126665812822545361903554658927481947779238319744040305905238009218786066235441023025425349522070539597) (376281373622298684956296549436770624979270985475909686456778430583025552504648703991453710497888615431) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (376281373622298684956296549436770624979270985475909686456778430583025552504648703991453710497888615431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (376281373622298684956296549436770624979270985475909686456778430583025552504648703991453710497888615431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (126665812822545361903554658927481947779238319744040305905238009218786066235441023025425349522070539597 : Int) * 376281373622298684956296549436770624979270985475909686456778430583025552504648703991453710497888615431 = (126665812822545361903554658927481947779238319744040305905238009218786066235441023025425349522070539597 : Int) * 376281373622298684956296549436770624979270985475909686456778430583025552504648703991453710497888615431 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G006082P08LogY ^ 2) * q11EdgeS004G006082P08LogH2)) = q11EdgeS004G006082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G006082P08LogY ^ 2) 1 4 q11EdgeS004G006082P08LogH2 q11EdgeS004G006082P08LogH1 q11EdgeS004G006082P08LogH2_exact hBridge32
theorem q11EdgeS004G006082P08LogH0_exact : hsum (q11EdgeS004G006082P08LogY ^ 2) 0 6 = q11EdgeS004G006082P08LogH0 := by
  have hBridge1 : q11EdgeS004G006082P08LogY = N3.frac (321481914555) (2520505170107) := rfl
  have hInt2 : (2520505170107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2520505170107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6352946312536117006391449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (321481914555 : Int) * (321481914555 : Int) * (6352946312536117006391449 : Int) = (103350621385948320848025 : Int) * 2520505170107 * 2520505170107 := rfl
  have hBridge6 : (q11EdgeS004G006082P08LogY * q11EdgeS004G006082P08LogY) = N3.frac (103350621385948320848025) (6352946312536117006391449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P08LogY ^ 2) = (q11EdgeS004G006082P08LogY * q11EdgeS004G006082P08LogY) := pow_two q11EdgeS004G006082P08LogY
  have hBridge8 : (q11EdgeS004G006082P08LogY ^ 2) = N3.frac (103350621385948320848025) (6352946312536117006391449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082P08LogH0 = N3.frac (801195451831124546287972296913048723483464971948713923469617263259888033044848239930319871057216651511791472421150205529865148) (796831788343269118380934386054079921337208155126965334864730570732248788349846766793889454464782602192542372606347040069283173) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G006082P08LogH1 = N3.frac (126665812822545361903554658927481947779238319744040305905238009218786066235441023025425349522070539597) (376281373622298684956296549436770624979270985475909686456778430583025552504648703991453710497888615431) := rfl
  have hInt19 : (6352946312536117006391449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (376281373622298684956296549436770624979270985475909686456778430583025552504648703991453710497888615431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (796831788343269118380934386054079921337208155126965334864730570732248788349846766793889454464782602192542372606347040069283173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (103350621385948320848025 : Int) * (126665812822545361903554658927481947779238319744040305905238009218786066235441023025425349522070539597 : Int) * (796831788343269118380934386054079921337208155126965334864730570732248788349846766793889454464782602192542372606347040069283173 : Int) = (4363663487855427907037910858968802146256816821748588604886692527639244695001473136430416592434049319249099814803165460581975 : Int) * 6352946312536117006391449 * 376281373622298684956296549436770624979270985475909686456778430583025552504648703991453710497888615431 := rfl
  have hBridge23 : ((q11EdgeS004G006082P08LogY ^ 2) * q11EdgeS004G006082P08LogH1) = N3.frac (4363663487855427907037910858968802146256816821748588604886692527639244695001473136430416592434049319249099814803165460581975) (796831788343269118380934386054079921337208155126965334864730570732248788349846766793889454464782602192542372606347040069283173) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (796831788343269118380934386054079921337208155126965334864730570732248788349846766793889454464782602192542372606347040069283173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (796831788343269118380934386054079921337208155126965334864730570732248788349846766793889454464782602192542372606347040069283173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 796831788343269118380934386054079921337208155126965334864730570732248788349846766793889454464782602192542372606347040069283173 + (4363663487855427907037910858968802146256816821748588604886692527639244695001473136430416592434049319249099814803165460581975 : Int) * 1) * (796831788343269118380934386054079921337208155126965334864730570732248788349846766793889454464782602192542372606347040069283173 : Int) = (801195451831124546287972296913048723483464971948713923469617263259888033044848239930319871057216651511791472421150205529865148 : Int) * 1 * 796831788343269118380934386054079921337208155126965334864730570732248788349846766793889454464782602192542372606347040069283173 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G006082P08LogY ^ 2) * q11EdgeS004G006082P08LogH1)) = N3.frac (801195451831124546287972296913048723483464971948713923469617263259888033044848239930319871057216651511791472421150205529865148) (796831788343269118380934386054079921337208155126965334864730570732248788349846766793889454464782602192542372606347040069283173) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (796831788343269118380934386054079921337208155126965334864730570732248788349846766793889454464782602192542372606347040069283173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (796831788343269118380934386054079921337208155126965334864730570732248788349846766793889454464782602192542372606347040069283173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (801195451831124546287972296913048723483464971948713923469617263259888033044848239930319871057216651511791472421150205529865148 : Int) * 796831788343269118380934386054079921337208155126965334864730570732248788349846766793889454464782602192542372606347040069283173 = (801195451831124546287972296913048723483464971948713923469617263259888033044848239930319871057216651511791472421150205529865148 : Int) * 796831788343269118380934386054079921337208155126965334864730570732248788349846766793889454464782602192542372606347040069283173 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G006082P08LogY ^ 2) * q11EdgeS004G006082P08LogH1)) = q11EdgeS004G006082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G006082P08LogY ^ 2) 0 5 q11EdgeS004G006082P08LogH1 q11EdgeS004G006082P08LogH0 q11EdgeS004G006082P08LogH1_exact hBridge32
theorem q11EdgeS004G006082P08LogP0_exact : (q11EdgeS004G006082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G006082P08LogP0 := by
  have hBridge1 : q11EdgeS004G006082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G006082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G006082P08LogP1_exact : (q11EdgeS004G006082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G006082P08LogP1 := by
  have hBridge1 : q11EdgeS004G006082P08LogP1 = N3.frac (103350621385948320848025) (6352946312536117006391449) := rfl
  have hBridge2 : q11EdgeS004G006082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G006082P08LogY = N3.frac (321481914555) (2520505170107) := rfl
  have hInt4 : (2520505170107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2520505170107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6352946312536117006391449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (321481914555 : Int) * (321481914555 : Int) * (6352946312536117006391449 : Int) = (103350621385948320848025 : Int) * 2520505170107 * 2520505170107 := rfl
  have hBridge8 : (q11EdgeS004G006082P08LogY * q11EdgeS004G006082P08LogY) = N3.frac (103350621385948320848025) (6352946312536117006391449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082P08LogY ^ 2) = (q11EdgeS004G006082P08LogY * q11EdgeS004G006082P08LogY) := pow_two q11EdgeS004G006082P08LogY
  have hBridge10 : (q11EdgeS004G006082P08LogY ^ 2) = N3.frac (103350621385948320848025) (6352946312536117006391449) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6352946312536117006391449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6352946312536117006391449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (103350621385948320848025 : Int) * (6352946312536117006391449 : Int) = (103350621385948320848025 : Int) * 1 * 6352946312536117006391449 := rfl
  have hBridge15 : (q11EdgeS004G006082P08LogP0 * (q11EdgeS004G006082P08LogY ^ 2)) = N3.frac (103350621385948320848025) (6352946312536117006391449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6352946312536117006391449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6352946312536117006391449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (103350621385948320848025 : Int) * 6352946312536117006391449 = (103350621385948320848025 : Int) * 6352946312536117006391449 := rfl
  have hBridge19 : (q11EdgeS004G006082P08LogP0 * (q11EdgeS004G006082P08LogY ^ 2)) = q11EdgeS004G006082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082P08LogY ^ 2) 0 q11EdgeS004G006082P08LogP0 q11EdgeS004G006082P08LogP1 q11EdgeS004G006082P08LogP0_exact hBridge19
theorem q11EdgeS004G006082P08LogP2_exact : (q11EdgeS004G006082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G006082P08LogP2 := by
  have hBridge1 : q11EdgeS004G006082P08LogP2 = N3.frac (10681350940861638416057367112460048855146400625) (40359926849966246461397494150314304967916620319601) := rfl
  have hBridge2 : q11EdgeS004G006082P08LogP1 = N3.frac (103350621385948320848025) (6352946312536117006391449) := rfl
  have hBridge3 : q11EdgeS004G006082P08LogY = N3.frac (321481914555) (2520505170107) := rfl
  have hInt4 : (2520505170107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2520505170107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6352946312536117006391449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (321481914555 : Int) * (321481914555 : Int) * (6352946312536117006391449 : Int) = (103350621385948320848025 : Int) * 2520505170107 * 2520505170107 := rfl
  have hBridge8 : (q11EdgeS004G006082P08LogY * q11EdgeS004G006082P08LogY) = N3.frac (103350621385948320848025) (6352946312536117006391449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082P08LogY ^ 2) = (q11EdgeS004G006082P08LogY * q11EdgeS004G006082P08LogY) := pow_two q11EdgeS004G006082P08LogY
  have hBridge10 : (q11EdgeS004G006082P08LogY ^ 2) = N3.frac (103350621385948320848025) (6352946312536117006391449) := hBridge9.trans hBridge8
  have hInt11 : (6352946312536117006391449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6352946312536117006391449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (40359926849966246461397494150314304967916620319601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (103350621385948320848025 : Int) * (103350621385948320848025 : Int) * (40359926849966246461397494150314304967916620319601 : Int) = (10681350940861638416057367112460048855146400625 : Int) * 6352946312536117006391449 * 6352946312536117006391449 := rfl
  have hBridge15 : (q11EdgeS004G006082P08LogP1 * (q11EdgeS004G006082P08LogY ^ 2)) = N3.frac (10681350940861638416057367112460048855146400625) (40359926849966246461397494150314304967916620319601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (40359926849966246461397494150314304967916620319601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (40359926849966246461397494150314304967916620319601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10681350940861638416057367112460048855146400625 : Int) * 40359926849966246461397494150314304967916620319601 = (10681350940861638416057367112460048855146400625 : Int) * 40359926849966246461397494150314304967916620319601 := rfl
  have hBridge19 : (q11EdgeS004G006082P08LogP1 * (q11EdgeS004G006082P08LogY ^ 2)) = q11EdgeS004G006082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082P08LogY ^ 2) 1 q11EdgeS004G006082P08LogP1 q11EdgeS004G006082P08LogP2 q11EdgeS004G006082P08LogP1_exact hBridge19
theorem q11EdgeS004G006082P08LogP3_exact : (q11EdgeS004G006082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G006082P08LogP3 := by
  have hBridge1 : q11EdgeS004G006082P08LogP3 = N3.frac (1103924256979434065391006593446715665323975218814147730651226390015625) (256404448455720485942400029087715793737605778208930203170281244342093491849) := rfl
  have hBridge2 : q11EdgeS004G006082P08LogP2 = N3.frac (10681350940861638416057367112460048855146400625) (40359926849966246461397494150314304967916620319601) := rfl
  have hBridge3 : q11EdgeS004G006082P08LogY = N3.frac (321481914555) (2520505170107) := rfl
  have hInt4 : (2520505170107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2520505170107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6352946312536117006391449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (321481914555 : Int) * (321481914555 : Int) * (6352946312536117006391449 : Int) = (103350621385948320848025 : Int) * 2520505170107 * 2520505170107 := rfl
  have hBridge8 : (q11EdgeS004G006082P08LogY * q11EdgeS004G006082P08LogY) = N3.frac (103350621385948320848025) (6352946312536117006391449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082P08LogY ^ 2) = (q11EdgeS004G006082P08LogY * q11EdgeS004G006082P08LogY) := pow_two q11EdgeS004G006082P08LogY
  have hBridge10 : (q11EdgeS004G006082P08LogY ^ 2) = N3.frac (103350621385948320848025) (6352946312536117006391449) := hBridge9.trans hBridge8
  have hInt11 : (40359926849966246461397494150314304967916620319601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6352946312536117006391449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (256404448455720485942400029087715793737605778208930203170281244342093491849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10681350940861638416057367112460048855146400625 : Int) * (103350621385948320848025 : Int) * (256404448455720485942400029087715793737605778208930203170281244342093491849 : Int) = (1103924256979434065391006593446715665323975218814147730651226390015625 : Int) * 40359926849966246461397494150314304967916620319601 * 6352946312536117006391449 := rfl
  have hBridge15 : (q11EdgeS004G006082P08LogP2 * (q11EdgeS004G006082P08LogY ^ 2)) = N3.frac (1103924256979434065391006593446715665323975218814147730651226390015625) (256404448455720485942400029087715793737605778208930203170281244342093491849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (256404448455720485942400029087715793737605778208930203170281244342093491849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (256404448455720485942400029087715793737605778208930203170281244342093491849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1103924256979434065391006593446715665323975218814147730651226390015625 : Int) * 256404448455720485942400029087715793737605778208930203170281244342093491849 = (1103924256979434065391006593446715665323975218814147730651226390015625 : Int) * 256404448455720485942400029087715793737605778208930203170281244342093491849 := rfl
  have hBridge19 : (q11EdgeS004G006082P08LogP2 * (q11EdgeS004G006082P08LogY ^ 2)) = q11EdgeS004G006082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082P08LogY ^ 2) 2 q11EdgeS004G006082P08LogP2 q11EdgeS004G006082P08LogP3 q11EdgeS004G006082P08LogP2_exact hBridge19
theorem q11EdgeS004G006082P08LogP4_exact : (q11EdgeS004G006082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G006082P08LogP4 := by
  have hBridge1 : q11EdgeS004G006082P08LogP4 = N3.frac (114091257921845808211331359361226305574552292010174595057861775631224003904826501893000390625) (1628923695334626341802149564661344696879960976086189118860512686506604123396747636326639439384799201) := rfl
  have hBridge2 : q11EdgeS004G006082P08LogP3 = N3.frac (1103924256979434065391006593446715665323975218814147730651226390015625) (256404448455720485942400029087715793737605778208930203170281244342093491849) := rfl
  have hBridge3 : q11EdgeS004G006082P08LogY = N3.frac (321481914555) (2520505170107) := rfl
  have hInt4 : (2520505170107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2520505170107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6352946312536117006391449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (321481914555 : Int) * (321481914555 : Int) * (6352946312536117006391449 : Int) = (103350621385948320848025 : Int) * 2520505170107 * 2520505170107 := rfl
  have hBridge8 : (q11EdgeS004G006082P08LogY * q11EdgeS004G006082P08LogY) = N3.frac (103350621385948320848025) (6352946312536117006391449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082P08LogY ^ 2) = (q11EdgeS004G006082P08LogY * q11EdgeS004G006082P08LogY) := pow_two q11EdgeS004G006082P08LogY
  have hBridge10 : (q11EdgeS004G006082P08LogY ^ 2) = N3.frac (103350621385948320848025) (6352946312536117006391449) := hBridge9.trans hBridge8
  have hInt11 : (256404448455720485942400029087715793737605778208930203170281244342093491849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6352946312536117006391449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1628923695334626341802149564661344696879960976086189118860512686506604123396747636326639439384799201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1103924256979434065391006593446715665323975218814147730651226390015625 : Int) * (103350621385948320848025 : Int) * (1628923695334626341802149564661344696879960976086189118860512686506604123396747636326639439384799201 : Int) = (114091257921845808211331359361226305574552292010174595057861775631224003904826501893000390625 : Int) * 256404448455720485942400029087715793737605778208930203170281244342093491849 * 6352946312536117006391449 := rfl
  have hBridge15 : (q11EdgeS004G006082P08LogP3 * (q11EdgeS004G006082P08LogY ^ 2)) = N3.frac (114091257921845808211331359361226305574552292010174595057861775631224003904826501893000390625) (1628923695334626341802149564661344696879960976086189118860512686506604123396747636326639439384799201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1628923695334626341802149564661344696879960976086189118860512686506604123396747636326639439384799201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1628923695334626341802149564661344696879960976086189118860512686506604123396747636326639439384799201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (114091257921845808211331359361226305574552292010174595057861775631224003904826501893000390625 : Int) * 1628923695334626341802149564661344696879960976086189118860512686506604123396747636326639439384799201 = (114091257921845808211331359361226305574552292010174595057861775631224003904826501893000390625 : Int) * 1628923695334626341802149564661344696879960976086189118860512686506604123396747636326639439384799201 := rfl
  have hBridge19 : (q11EdgeS004G006082P08LogP3 * (q11EdgeS004G006082P08LogY ^ 2)) = q11EdgeS004G006082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082P08LogY ^ 2) 3 q11EdgeS004G006082P08LogP3 q11EdgeS004G006082P08LogP4 q11EdgeS004G006082P08LogP3_exact hBridge19
theorem q11EdgeS004G006082P08LogP5_exact : (q11EdgeS004G006082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G006082P08LogP5 := by
  have hBridge1 : q11EdgeS004G006082P08LogP5 = N3.frac (11791402400927263163263315204135736619861582974833912355989560744840033864701319998309230132807142913874156259765625) (10348464783678819719232914104598440536846859157493056296944552866652581666881126841479083824217955872630420423459052468432249) := rfl
  have hBridge2 : q11EdgeS004G006082P08LogP4 = N3.frac (114091257921845808211331359361226305574552292010174595057861775631224003904826501893000390625) (1628923695334626341802149564661344696879960976086189118860512686506604123396747636326639439384799201) := rfl
  have hBridge3 : q11EdgeS004G006082P08LogY = N3.frac (321481914555) (2520505170107) := rfl
  have hInt4 : (2520505170107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2520505170107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6352946312536117006391449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (321481914555 : Int) * (321481914555 : Int) * (6352946312536117006391449 : Int) = (103350621385948320848025 : Int) * 2520505170107 * 2520505170107 := rfl
  have hBridge8 : (q11EdgeS004G006082P08LogY * q11EdgeS004G006082P08LogY) = N3.frac (103350621385948320848025) (6352946312536117006391449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082P08LogY ^ 2) = (q11EdgeS004G006082P08LogY * q11EdgeS004G006082P08LogY) := pow_two q11EdgeS004G006082P08LogY
  have hBridge10 : (q11EdgeS004G006082P08LogY ^ 2) = N3.frac (103350621385948320848025) (6352946312536117006391449) := hBridge9.trans hBridge8
  have hInt11 : (1628923695334626341802149564661344696879960976086189118860512686506604123396747636326639439384799201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6352946312536117006391449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10348464783678819719232914104598440536846859157493056296944552866652581666881126841479083824217955872630420423459052468432249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (114091257921845808211331359361226305574552292010174595057861775631224003904826501893000390625 : Int) * (103350621385948320848025 : Int) * (10348464783678819719232914104598440536846859157493056296944552866652581666881126841479083824217955872630420423459052468432249 : Int) = (11791402400927263163263315204135736619861582974833912355989560744840033864701319998309230132807142913874156259765625 : Int) * 1628923695334626341802149564661344696879960976086189118860512686506604123396747636326639439384799201 * 6352946312536117006391449 := rfl
  have hBridge15 : (q11EdgeS004G006082P08LogP4 * (q11EdgeS004G006082P08LogY ^ 2)) = N3.frac (11791402400927263163263315204135736619861582974833912355989560744840033864701319998309230132807142913874156259765625) (10348464783678819719232914104598440536846859157493056296944552866652581666881126841479083824217955872630420423459052468432249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10348464783678819719232914104598440536846859157493056296944552866652581666881126841479083824217955872630420423459052468432249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (10348464783678819719232914104598440536846859157493056296944552866652581666881126841479083824217955872630420423459052468432249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11791402400927263163263315204135736619861582974833912355989560744840033864701319998309230132807142913874156259765625 : Int) * 10348464783678819719232914104598440536846859157493056296944552866652581666881126841479083824217955872630420423459052468432249 = (11791402400927263163263315204135736619861582974833912355989560744840033864701319998309230132807142913874156259765625 : Int) * 10348464783678819719232914104598440536846859157493056296944552866652581666881126841479083824217955872630420423459052468432249 := rfl
  have hBridge19 : (q11EdgeS004G006082P08LogP4 * (q11EdgeS004G006082P08LogY ^ 2)) = q11EdgeS004G006082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082P08LogY ^ 2) 4 q11EdgeS004G006082P08LogP4 q11EdgeS004G006082P08LogP5 q11EdgeS004G006082P08LogP4_exact hBridge19
theorem q11EdgeS004G006082P08LogP6_exact : (q11EdgeS004G006082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G006082P08LogP6 := by
  have hBridge1 : q11EdgeS004G006082P08LogP6 = N3.frac (1218648765147595580834935693971874712648153010877376842586963827551381478274918390812529357500717795201122140281227327615282924687744140625) (65743241187882223488386839814416645876199045759593264929009299980738406511152414910495839727283272297639077846004698612672577523731117477441829438801) := rfl
  have hBridge2 : q11EdgeS004G006082P08LogP5 = N3.frac (11791402400927263163263315204135736619861582974833912355989560744840033864701319998309230132807142913874156259765625) (10348464783678819719232914104598440536846859157493056296944552866652581666881126841479083824217955872630420423459052468432249) := rfl
  have hBridge3 : q11EdgeS004G006082P08LogY = N3.frac (321481914555) (2520505170107) := rfl
  have hInt4 : (2520505170107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2520505170107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6352946312536117006391449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (321481914555 : Int) * (321481914555 : Int) * (6352946312536117006391449 : Int) = (103350621385948320848025 : Int) * 2520505170107 * 2520505170107 := rfl
  have hBridge8 : (q11EdgeS004G006082P08LogY * q11EdgeS004G006082P08LogY) = N3.frac (103350621385948320848025) (6352946312536117006391449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082P08LogY ^ 2) = (q11EdgeS004G006082P08LogY * q11EdgeS004G006082P08LogY) := pow_two q11EdgeS004G006082P08LogY
  have hBridge10 : (q11EdgeS004G006082P08LogY ^ 2) = N3.frac (103350621385948320848025) (6352946312536117006391449) := hBridge9.trans hBridge8
  have hInt11 : (10348464783678819719232914104598440536846859157493056296944552866652581666881126841479083824217955872630420423459052468432249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6352946312536117006391449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (65743241187882223488386839814416645876199045759593264929009299980738406511152414910495839727283272297639077846004698612672577523731117477441829438801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11791402400927263163263315204135736619861582974833912355989560744840033864701319998309230132807142913874156259765625 : Int) * (103350621385948320848025 : Int) * (65743241187882223488386839814416645876199045759593264929009299980738406511152414910495839727283272297639077846004698612672577523731117477441829438801 : Int) = (1218648765147595580834935693971874712648153010877376842586963827551381478274918390812529357500717795201122140281227327615282924687744140625 : Int) * 10348464783678819719232914104598440536846859157493056296944552866652581666881126841479083824217955872630420423459052468432249 * 6352946312536117006391449 := rfl
  have hBridge15 : (q11EdgeS004G006082P08LogP5 * (q11EdgeS004G006082P08LogY ^ 2)) = N3.frac (1218648765147595580834935693971874712648153010877376842586963827551381478274918390812529357500717795201122140281227327615282924687744140625) (65743241187882223488386839814416645876199045759593264929009299980738406511152414910495839727283272297639077846004698612672577523731117477441829438801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (65743241187882223488386839814416645876199045759593264929009299980738406511152414910495839727283272297639077846004698612672577523731117477441829438801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (65743241187882223488386839814416645876199045759593264929009299980738406511152414910495839727283272297639077846004698612672577523731117477441829438801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1218648765147595580834935693971874712648153010877376842586963827551381478274918390812529357500717795201122140281227327615282924687744140625 : Int) * 65743241187882223488386839814416645876199045759593264929009299980738406511152414910495839727283272297639077846004698612672577523731117477441829438801 = (1218648765147595580834935693971874712648153010877376842586963827551381478274918390812529357500717795201122140281227327615282924687744140625 : Int) * 65743241187882223488386839814416645876199045759593264929009299980738406511152414910495839727283272297639077846004698612672577523731117477441829438801 := rfl
  have hBridge19 : (q11EdgeS004G006082P08LogP5 * (q11EdgeS004G006082P08LogY ^ 2)) = q11EdgeS004G006082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082P08LogY ^ 2) 5 q11EdgeS004G006082P08LogP5 q11EdgeS004G006082P08LogP6 q11EdgeS004G006082P08LogP5_exact hBridge19
def q11EdgeS004G006082P08LogPositive : QI := ⟨((282013955305 : Rat) / 1099511627776), ((282013955317 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G006082P08LogPositive_exact : logPos q11EdgeS004G006082P08LogArgument q11EdgeS004G006082P08LogK = q11EdgeS004G006082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G006082P08LogArgument q11EdgeS004G006082P08LogK q11EdgeS004G006082P08LogDown q11EdgeS004G006082P08LogUp q11EdgeS004G006082P08LogY q11EdgeS004G006082P08LogH0 q11EdgeS004G006082P08LogP6 q11EdgeS004G006082P08LogPositive
    q11EdgeS004G006082P08LogDown_exact q11EdgeS004G006082P08LogUp_exact q11EdgeS004G006082P08LogY_exact q11EdgeS004G006082P08LogH0_exact q11EdgeS004G006082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G006082P08LogDown = N3.frac (1420993542331) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G006082P08LogUp = N3.frac (355248385583) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G006082P08LogY = N3.frac (321481914555) (2520505170107) := rfl
  have hBridge7 : q11EdgeS004G006082P08LogH0 = N3.frac (801195451831124546287972296913048723483464971948713923469617263259888033044848239930319871057216651511791472421150205529865148) (796831788343269118380934386054079921337208155126965334864730570732248788349846766793889454464782602192542372606347040069283173) := rfl
  have hBridge8 : q11EdgeS004G006082P08LogP6 = N3.frac (1218648765147595580834935693971874712648153010877376842586963827551381478274918390812529357500717795201122140281227327615282924687744140625) (65743241187882223488386839814416645876199045759593264929009299980738406511152414910495839727283272297639077846004698612672577523731117477441829438801) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1420993542331 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1420993542330 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G006082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2520505170107 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2520505170106 rfl
  have hInt15 : (0 : Int) * 2520505170107 ≤ (321481914555 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 321481914555 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G006082P08LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2520505170107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (796831788343269118380934386054079921337208155126965334864730570732248788349846766793889454464782602192542372606347040069283173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2008418642224816548933216945146844320631413019946759405535919945018209927830375164765216298433910303380088124032966123177704529027917709511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (321481914555 : Int) * (801195451831124546287972296913048723483464971948713923469617263259888033044848239930319871057216651511791472421150205529865148 : Int) * (2008418642224816548933216945146844320631413019946759405535919945018209927830375164765216298433910303380088124032966123177704529027917709511 : Int) = (257569847787428199679313052380407819987463108067351921386998306165868265398190918352221231941034741077436957711873849348972796010008429140 : Int) * 2520505170107 * 796831788343269118380934386054079921337208155126965334864730570732248788349846766793889454464782602192542372606347040069283173 := rfl
  have hBridge21 : (q11EdgeS004G006082P08LogY * q11EdgeS004G006082P08LogH0) = N3.frac (257569847787428199679313052380407819987463108067351921386998306165868265398190918352221231941034741077436957711873849348972796010008429140) (2008418642224816548933216945146844320631413019946759405535919945018209927830375164765216298433910303380088124032966123177704529027917709511) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (2008418642224816548933216945146844320631413019946759405535919945018209927830375164765216298433910303380088124032966123177704529027917709511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2008418642224816548933216945146844320631413019946759405535919945018209927830375164765216298433910303380088124032966123177704529027917709511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (257569847787428199679313052380407819987463108067351921386998306165868265398190918352221231941034741077436957711873849348972796010008429140 : Int) * (2008418642224816548933216945146844320631413019946759405535919945018209927830375164765216298433910303380088124032966123177704529027917709511 : Int) = (515139695574856399358626104760815639974926216134703842773996612331736530796381836704442463882069482154873915423747698697945592020016858280 : Int) * 1 * 2008418642224816548933216945146844320631413019946759405535919945018209927830375164765216298433910303380088124032966123177704529027917709511 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G006082P08LogY * q11EdgeS004G006082P08LogH0)) = N3.frac (515139695574856399358626104760815639974926216134703842773996612331736530796381836704442463882069482154873915423747698697945592020016858280) (2008418642224816548933216945146844320631413019946759405535919945018209927830375164765216298433910303380088124032966123177704529027917709511) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2520505170107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (65743241187882223488386839814416645876199045759593264929009299980738406511152414910495839727283272297639077846004698612672577523731117477441829438801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (165706179313648612460677862625456388325161455894874699247024102926936049126860333936583159691531932731536384640734688027055561917346045086808719044842394851121707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (321481914555 : Int) * (1218648765147595580834935693971874712648153010877376842586963827551381478274918390812529357500717795201122140281227327615282924687744140625 : Int) * (165706179313648612460677862625456388325161455894874699247024102926936049126860333936583159691531932731536384640734688027055561917346045086808719044842394851121707 : Int) = (391773538189735584481672392328385854944718704021446847691077990365748975270986902914791659931474806588015136942008247406947377106615861872108154296875 : Int) * 2520505170107 * 65743241187882223488386839814416645876199045759593264929009299980738406511152414910495839727283272297639077846004698612672577523731117477441829438801 := rfl
  have hBridge31 : (q11EdgeS004G006082P08LogY * q11EdgeS004G006082P08LogP6) = N3.frac (391773538189735584481672392328385854944718704021446847691077990365748975270986902914791659931474806588015136942008247406947377106615861872108154296875) (165706179313648612460677862625456388325161455894874699247024102926936049126860333936583159691531932731536384640734688027055561917346045086808719044842394851121707) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2520505170107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2520505170107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (6352946312536117006391449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (321481914555 : Int) * (321481914555 : Int) * (6352946312536117006391449 : Int) = (103350621385948320848025 : Int) * 2520505170107 * 2520505170107 := rfl
  have hBridge36 : (q11EdgeS004G006082P08LogY * q11EdgeS004G006082P08LogY) = N3.frac (103350621385948320848025) (6352946312536117006391449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G006082P08LogY ^ 2) = (q11EdgeS004G006082P08LogY * q11EdgeS004G006082P08LogY) := pow_two q11EdgeS004G006082P08LogY
  have hBridge38 : (q11EdgeS004G006082P08LogY ^ 2) = N3.frac (103350621385948320848025) (6352946312536117006391449) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (6352946312536117006391449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (6352946312536117006391449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 6352946312536117006391449 - (103350621385948320848025 : Int) * 1) * (6352946312536117006391449 : Int) = (6249595691150168685543424 : Int) * 1 * 6352946312536117006391449 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G006082P08LogY ^ 2)) = N3.frac (6249595691150168685543424) (6352946312536117006391449) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (165706179313648612460677862625456388325161455894874699247024102926936049126860333936583159691531932731536384640734688027055561917346045086808719044842394851121707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6352946312536117006391449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (163010447954206308376653666687140515301633823862714039236923317571415847832529120191531413749951695312967042163420607621227608830723291286063934465051246966341632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6249595691150168685543424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (391773538189735584481672392328385854944718704021446847691077990365748975270986902914791659931474806588015136942008247406947377106615861872108154296875 : Int) * 6352946312536117006391449 * (163010447954206308376653666687140515301633823862714039236923317571415847832529120191531413749951695312967042163420607621227608830723291286063934465051246966341632 : Int) = (391773538189735584481672392328385854944718704021446847691077990365748975270986902914791659931474806588015136942008247406947377106615861872108154296875 : Int) * 165706179313648612460677862625456388325161455894874699247024102926936049126860333936583159691531932731536384640734688027055561917346045086808719044842394851121707 * (6249595691150168685543424 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G006082P08LogY * q11EdgeS004G006082P08LogP6) / ((1 : Rat) - (q11EdgeS004G006082P08LogY ^ 2))) = N3.frac (391773538189735584481672392328385854944718704021446847691077990365748975270986902914791659931474806588015136942008247406947377106615861872108154296875) (163010447954206308376653666687140515301633823862714039236923317571415847832529120191531413749951695312967042163420607621227608830723291286063934465051246966341632) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (163010447954206308376653666687140515301633823862714039236923317571415847832529120191531413749951695312967042163420607621227608830723291286063934465051246966341632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (81505223977103154188326833343570257650816911931357019618461658785707923916264560095765706874975847656483521081710303810613804415361645643031967232525623483170816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (391773538189735584481672392328385854944718704021446847691077990365748975270986902914791659931474806588015136942008247406947377106615861872108154296875 : Int) * (81505223977103154188326833343570257650816911931357019618461658785707923916264560095765706874975847656483521081710303810613804415361645643031967232525623483170816 : Int) = (391773538189735584481672392328385854944718704021446847691077990365748975270986902914791659931474806588015136942008247406947377106615861872108154296875 : Int) * 1 * 163010447954206308376653666687140515301633823862714039236923317571415847832529120191531413749951695312967042163420607621227608830723291286063934465051246966341632 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G006082P08LogY * q11EdgeS004G006082P08LogP6) / ((1 : Rat) - (q11EdgeS004G006082P08LogY ^ 2)))) = N3.frac (391773538189735584481672392328385854944718704021446847691077990365748975270986902914791659931474806588015136942008247406947377106615861872108154296875) (81505223977103154188326833343570257650816911931357019618461658785707923916264560095765706874975847656483521081710303810613804415361645643031967232525623483170816) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS004G006082P08LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS004G006082P08LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS004G006082P08LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G006082P08LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((355248385583 : Int) * 1099511627776 - (1420993542331 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS004G006082P08LogUp - q11EdgeS004G006082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1420993542331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1420993542331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1420993542331 : Int) = (1 : Int) * 1099511627776 * (1420993542331 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G006082P08LogUp - q11EdgeS004G006082P08LogDown) / q11EdgeS004G006082P08LogDown) = N3.frac (1) (1420993542331) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (2008418642224816548933216945146844320631413019946759405535919945018209927830375164765216298433910303380088124032966123177704529027917709511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (81505223977103154188326833343570257650816911931357019618461658785707923916264560095765706874975847656483521081710303810613804415361645643031967232525623483170816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (570536567839722079318287833404991803555718383519499137329231611499955467413851920670359948124830933595384647571972126674296630907531519501223770627679364382195712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((515139695574856399358626104760815639974926216134703842773996612331736530796381836704442463882069482154873915423747698697945592020016858280 : Int) * 81505223977103154188326833343570257650816911931357019618461658785707923916264560095765706874975847656483521081710303810613804415361645643031967232525623483170816 - (391773538189735584481672392328385854944718704021446847691077990365748975270986902914791659931474806588015136942008247406947377106615861872108154296875 : Int) * 2008418642224816548933216945146844320631413019946759405535919945018209927830375164765216298433910303380088124032966123177704529027917709511) * (570536567839722079318287833404991803555718383519499137329231611499955467413851920670359948124830933595384647571972126674296630907531519501223770627679364382195712 : Int) = (146337037352031774884088243930305497742627307421495577824041657442872509064543608023769706157873205177129982135112537920695155665479673561456892701605452146919635 : Int) * 2008418642224816548933216945146844320631413019946759405535919945018209927830375164765216298433910303380088124032966123177704529027917709511 * 81505223977103154188326833343570257650816911931357019618461658785707923916264560095765706874975847656483521081710303810613804415361645643031967232525623483170816 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G006082P08LogY * q11EdgeS004G006082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G006082P08LogY * q11EdgeS004G006082P08LogP6) / ((1 : Rat) - (q11EdgeS004G006082P08LogY ^ 2))))) = N3.frac (146337037352031774884088243930305497742627307421495577824041657442872509064543608023769706157873205177129982135112537920695155665479673561456892701605452146919635) (570536567839722079318287833404991803555718383519499137329231611499955467413851920670359948124830933595384647571972126674296630907531519501223770627679364382195712) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G006082P08LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (570536567839722079318287833404991803555718383519499137329231611499955467413851920670359948124830933595384647571972126674296630907531519501223770627679364382195712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (570536567839722079318287833404991803555718383519499137329231611499955467413851920670359948124830933595384647571972126674296630907531519501223770627679364382195712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((146337037352031774884088243930305497742627307421495577824041657442872509064543608023769706157873205177129982135112537920695155665479673561456892701605452146919635 : Int) * 1 + (0 : Int) * 570536567839722079318287833404991803555718383519499137329231611499955467413851920670359948124830933595384647571972126674296630907531519501223770627679364382195712) * (570536567839722079318287833404991803555718383519499137329231611499955467413851920670359948124830933595384647571972126674296630907531519501223770627679364382195712 : Int) = (146337037352031774884088243930305497742627307421495577824041657442872509064543608023769706157873205177129982135112537920695155665479673561456892701605452146919635 : Int) * 570536567839722079318287833404991803555718383519499137329231611499955467413851920670359948124830933595384647571972126674296630907531519501223770627679364382195712 * 1 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G006082P08LogY * q11EdgeS004G006082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G006082P08LogY * q11EdgeS004G006082P08LogP6) / ((1 : Rat) - (q11EdgeS004G006082P08LogY ^ 2))))) + ((q11EdgeS004G006082P08LogK : Rat) * L2.lo)) = N3.frac (146337037352031774884088243930305497742627307421495577824041657442872509064543608023769706157873205177129982135112537920695155665479673561456892701605452146919635) (570536567839722079318287833404991803555718383519499137329231611499955467413851920670359948124830933595384647571972126674296630907531519501223770627679364382195712) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (2008418642224816548933216945146844320631413019946759405535919945018209927830375164765216298433910303380088124032966123177704529027917709511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (81505223977103154188326833343570257650816911931357019618461658785707923916264560095765706874975847656483521081710303810613804415361645643031967232525623483170816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (51866960712702007210753439400453800323247125774499921575384691954541406128531992788214540738620993963216786142906556970390602809775592681929433693425396762017792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((515139695574856399358626104760815639974926216134703842773996612331736530796381836704442463882069482154873915423747698697945592020016858280 : Int) * 81505223977103154188326833343570257650816911931357019618461658785707923916264560095765706874975847656483521081710303810613804415361645643031967232525623483170816 + (391773538189735584481672392328385854944718704021446847691077990365748975270986902914791659931474806588015136942008247406947377106615861872108154296875 : Int) * 2008418642224816548933216945146844320631413019946759405535919945018209927830375164765216298433910303380088124032966123177704529027917709511) * (51866960712702007210753439400453800323247125774499921575384691954541406128531992788214540738620993963216786142906556970390602809775592681929433693425396762017792 : Int) = (13303367032501509492613140192095355566838609944611058152758355755504327357242190334323956618061844401470057220667704530716661011743357894631774069801360573370535 : Int) * 2008418642224816548933216945146844320631413019946759405535919945018209927830375164765216298433910303380088124032966123177704529027917709511 * 81505223977103154188326833343570257650816911931357019618461658785707923916264560095765706874975847656483521081710303810613804415361645643031967232525623483170816 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G006082P08LogY * q11EdgeS004G006082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G006082P08LogY * q11EdgeS004G006082P08LogP6) / ((1 : Rat) - (q11EdgeS004G006082P08LogY ^ 2))))) = N3.frac (13303367032501509492613140192095355566838609944611058152758355755504327357242190334323956618061844401470057220667704530716661011743357894631774069801360573370535) (51866960712702007210753439400453800323247125774499921575384691954541406128531992788214540738620993963216786142906556970390602809775592681929433693425396762017792) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (51866960712702007210753439400453800323247125774499921575384691954541406128531992788214540738620993963216786142906556970390602809775592681929433693425396762017792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1420993542331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (570536567839722079318287833404991803555718383519499137329231611499955467413851920670359948124830933595384647571972126674296630907531519501223770627679364382195712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((13303367032501509492613140192095355566838609944611058152758355755504327357242190334323956618061844401470057220667704530716661011743357894631774069801360573370535 : Int) * 1420993542331 + (1 : Int) * 51866960712702007210753439400453800323247125774499921575384691954541406128531992788214540738620993963216786142906556970390602809775592681929433693425396762017792) * (570536567839722079318287833404991803555718383519499137329231611499955467413851920670359948124830933595384647571972126674296630907531519501223770627679364382195712 : Int) = (146337037357918109809756955169387191984256446282053840733011117199790698646824929390238151758939882447653501085022244144807237086991588118844542630311733057435437 : Int) * 51866960712702007210753439400453800323247125774499921575384691954541406128531992788214540738620993963216786142906556970390602809775592681929433693425396762017792 * 1420993542331 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G006082P08LogY * q11EdgeS004G006082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G006082P08LogY * q11EdgeS004G006082P08LogP6) / ((1 : Rat) - (q11EdgeS004G006082P08LogY ^ 2))))) + ((q11EdgeS004G006082P08LogUp - q11EdgeS004G006082P08LogDown) / q11EdgeS004G006082P08LogDown)) = N3.frac (146337037357918109809756955169387191984256446282053840733011117199790698646824929390238151758939882447653501085022244144807237086991588118844542630311733057435437) (570536567839722079318287833404991803555718383519499137329231611499955467413851920670359948124830933595384647571972126674296630907531519501223770627679364382195712) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G006082P08LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (570536567839722079318287833404991803555718383519499137329231611499955467413851920670359948124830933595384647571972126674296630907531519501223770627679364382195712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (570536567839722079318287833404991803555718383519499137329231611499955467413851920670359948124830933595384647571972126674296630907531519501223770627679364382195712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((146337037357918109809756955169387191984256446282053840733011117199790698646824929390238151758939882447653501085022244144807237086991588118844542630311733057435437 : Int) * 1 + (0 : Int) * 570536567839722079318287833404991803555718383519499137329231611499955467413851920670359948124830933595384647571972126674296630907531519501223770627679364382195712) * (570536567839722079318287833404991803555718383519499137329231611499955467413851920670359948124830933595384647571972126674296630907531519501223770627679364382195712 : Int) = (146337037357918109809756955169387191984256446282053840733011117199790698646824929390238151758939882447653501085022244144807237086991588118844542630311733057435437 : Int) * 570536567839722079318287833404991803555718383519499137329231611499955467413851920670359948124830933595384647571972126674296630907531519501223770627679364382195712 * 1 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G006082P08LogY * q11EdgeS004G006082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G006082P08LogY * q11EdgeS004G006082P08LogP6) / ((1 : Rat) - (q11EdgeS004G006082P08LogY ^ 2))))) + ((q11EdgeS004G006082P08LogUp - q11EdgeS004G006082P08LogDown) / q11EdgeS004G006082P08LogDown)) + ((q11EdgeS004G006082P08LogK : Rat) * L2.hi)) = N3.frac (146337037357918109809756955169387191984256446282053840733011117199790698646824929390238151758939882447653501085022244144807237086991588118844542630311733057435437) (570536567839722079318287833404991803555718383519499137329231611499955467413851920670359948124830933595384647571972126674296630907531519501223770627679364382195712) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (570536567839722079318287833404991803555718383519499137329231611499955467413851920670359948124830933595384647571972126674296630907531519501223770627679364382195712 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (282013955305 : Int) * 570536567839722079318287833404991803555718383519499137329231611499955467413851920670359948124830933595384647571972126674296630907531519501223770627679364382195712 ≤ (146337037352031774884088243930305497742627307421495577824041657442872509064543608023769706157873205177129982135112537920695155665479673561456892701605452146919635 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 230286663188968886434905268104339998881689794945750126704172974057238010931828068662189194870388110666062431499168642160588880901722925799244875824731321375129600 rfl
  have hInt114 : (146337037352031774884088243930305497742627307421495577824041657442872509064543608023769706157873205177129982135112537920695155665479673561456892701605452146919635 : Int) * 1099511627776 < ((282013955305 : Int)+1) * 570536567839722079318287833404991803555718383519499137329231611499955467413851920670359948124830933595384647571972126674296630907531519501223770627679364382195712 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 340249904650753192883382565300651804674028588573749010625058637442717456482023852008170753254442822929322216072803484513707750005808593701978894802948043007066111 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G006082P08LogY * q11EdgeS004G006082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G006082P08LogY * q11EdgeS004G006082P08LogP6) / ((1 : Rat) - (q11EdgeS004G006082P08LogY ^ 2))))) + ((q11EdgeS004G006082P08LogK : Rat) * L2.lo))) = N3.frac (282013955305) 1099511627776 := root129_rdn_cert (282013955305 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (570536567839722079318287833404991803555718383519499137329231611499955467413851920670359948124830933595384647571972126674296630907531519501223770627679364382195712 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((282013955317 : Int)-1) * 570536567839722079318287833404991803555718383519499137329231611499955467413851920670359948124830933595384647571972126674296630907531519501223770627679364382195712 < (146337037357918109809756955169387191984256446282053840733011117199790698646824929390238151758939882447653501085022244144807237086991588118844542630311733057435437 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 426478112708750673728558643707010490454341111359235224083069152434829012585346188657558813122222865423634606902908552777339098890401750636876672636603165961093119 rfl
  have hInt118 : (146337037357918109809756955169387191984256446282053840733011117199790698646824929390238151758939882447653501085022244144807237086991588118844542630311733057435437 : Int) * 1099511627776 ≤ (282013955317 : Int) * 570536567839722079318287833404991803555718383519499137329231611499955467413851920670359948124830933595384647571972126674296630907531519501223770627679364382195712 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 144058455130971405589729189697981313101377272160263913246162459065126454828505732012801135002608068171750040669063573896957532017129768864347097991076198421102592 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G006082P08LogY * q11EdgeS004G006082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G006082P08LogY * q11EdgeS004G006082P08LogP6) / ((1 : Rat) - (q11EdgeS004G006082P08LogY ^ 2))))) + ((q11EdgeS004G006082P08LogUp - q11EdgeS004G006082P08LogDown) / q11EdgeS004G006082P08LogDown)) + ((q11EdgeS004G006082P08LogK : Rat) * L2.hi))) = N3.frac (282013955317) 1099511627776 := root129_rup_cert (282013955317 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G006082P08LogPositive.lo = N3.frac (282013955305) (1099511627776) := rfl
  have hBridge121 : q11EdgeS004G006082P08LogPositive.hi = N3.frac (282013955317) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (282013955305 : Int) * 1099511627776 = (282013955305 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G006082P08LogY * q11EdgeS004G006082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G006082P08LogY * q11EdgeS004G006082P08LogP6) / ((1 : Rat) - (q11EdgeS004G006082P08LogY ^ 2))))) + ((q11EdgeS004G006082P08LogK : Rat) * L2.lo))) = q11EdgeS004G006082P08LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (282013955317 : Int) * 1099511627776 = (282013955317 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G006082P08LogY * q11EdgeS004G006082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G006082P08LogY * q11EdgeS004G006082P08LogP6) / ((1 : Rat) - (q11EdgeS004G006082P08LogY ^ 2))))) + ((q11EdgeS004G006082P08LogUp - q11EdgeS004G006082P08LogDown) / q11EdgeS004G006082P08LogDown)) + ((q11EdgeS004G006082P08LogK : Rat) * L2.hi))) = q11EdgeS004G006082P08LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G006082P08LogValue : QI := ⟨((282013955305 : Rat) / 1099511627776), ((282013955317 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G006082P08LogValue_exact : logI q11EdgeS004G006082P08LogArgument = q11EdgeS004G006082P08LogValue := by
  refine q11LogI082_exact q11EdgeS004G006082P08LogArgument q11EdgeS004G006082P08LogK q11EdgeS004G006082P08LogPositive q11EdgeS004G006082P08LogValue q11EdgeS004G006082P08LogK_exact q11EdgeS004G006082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G006082P08LogArgument = N3.frac (2381786984439546078975739554308057456443921) (1842937639238312068403657790713748025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1842937639238312068403657790713748025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1842937639238312068403657790713748024999999 rfl
  have hInt7 : (0 : Int) * 1842937639238312068403657790713748025000000 < (2381786984439546078975739554308057456443921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2381786984439546078975739554308057456443920 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G006082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G006082P08LogPositive.lo = N3.frac (282013955305) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G006082P08LogPositive.hi = N3.frac (282013955317) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G006082P08LogValue.lo = N3.frac (282013955305) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G006082P08LogValue.hi = N3.frac (282013955317) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (282013955305 : Int) * 1099511627776 = (282013955305 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G006082P08LogPositive.lo = q11EdgeS004G006082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (282013955317 : Int) * 1099511627776 = (282013955317 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G006082P08LogPositive.hi = q11EdgeS004G006082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G006082P08AtanMagnitude : Rat := ((1294910740172233637911 : Rat) / 839638707675000000000)
def q11EdgeS004G006082P08AtanReduced : Rat := ((839638707675000000000 : Rat) / 1294910740172233637911)
def q11EdgeS004G006082P08AtanRatio : Rat := ((-526177389816700913733 : Rat) / 7698559083713934551644)
def q11EdgeS004G006082P08AtanDown : Rat := ((-18787222131 : Rat) / 274877906944)
def q11EdgeS004G006082P08AtanUp : Rat := ((-75148888523 : Rat) / 1099511627776)
def q11EdgeS004G006082P08AtanIndex : Nat := 3
theorem q11EdgeS004G006082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G006082P08AtanArgument = q11EdgeS004G006082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS004G006082P08AtanArgument = N3.frac (1294910740172233637911) (839638707675000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (839638707675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 839638707674999999999 rfl
  have hInt5 : (0 : Int) * 839638707675000000000 ≤ (1294910740172233637911 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1294910740172233637911 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G006082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G006082P08AtanMagnitude = N3.frac (1294910740172233637911) (839638707675000000000) := rfl
  have hInt8 : (839638707675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (839638707675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1294910740172233637911 : Int) * 839638707675000000000 = (1294910740172233637911 : Int) * 839638707675000000000 := rfl
  have hBridge11 : q11EdgeS004G006082P08AtanArgument = q11EdgeS004G006082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G006082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS004G006082P08AtanMagnitude = q11EdgeS004G006082P08AtanReduced := by
  have hBridge1 : q11EdgeS004G006082P08AtanMagnitude = N3.frac (1294910740172233637911) (839638707675000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (839638707675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 839638707674999999999 rfl
  have hInt5 : (1 : Int) * 839638707675000000000 < (1294910740172233637911 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 455272032497233637910 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G006082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (839638707675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1294910740172233637911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1294910740172233637911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 839638707675000000000 * (1294910740172233637911 : Int) = (839638707675000000000 : Int) * 1 * (1294910740172233637911 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G006082P08AtanMagnitude) = N3.frac (839638707675000000000) (1294910740172233637911) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G006082P08AtanReduced = N3.frac (839638707675000000000) (1294910740172233637911) := rfl
  have hInt14 : (1294910740172233637911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1294910740172233637911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (839638707675000000000 : Int) * 1294910740172233637911 = (839638707675000000000 : Int) * 1294910740172233637911 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G006082P08AtanMagnitude) = q11EdgeS004G006082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G006082P08AtanIndex_exact : atIdx q11EdgeS004G006082P08AtanReduced = q11EdgeS004G006082P08AtanIndex := by
  have hBridge1 : q11EdgeS004G006082P08AtanReduced = N3.frac (839638707675000000000) (1294910740172233637911) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (1294910740172233637911 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1294910740172233637910 rfl
  have hInt12 : (1 : Int) * 1294910740172233637911 ≤ (839638707675000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5422198921227766362089 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G006082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (1294910740172233637911 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1294910740172233637910 rfl
  have hInt24 : (3 : Int) * 1294910740172233637911 ≤ (839638707675000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2832377440883299086267 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G006082P08AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (1294910740172233637911 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1294910740172233637910 rfl
  have hInt36 : (5 : Int) * 1294910740172233637911 ≤ (839638707675000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 242555960538831810445 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G006082P08AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G006082P08AtanIndex]
theorem q11EdgeS004G006082P08AtanRatio_exact : (q11EdgeS004G006082P08AtanReduced - (q11EdgeS004G006082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS004G006082P08AtanReduced * ((q11EdgeS004G006082P08AtanIndex : Rat) / 4)) = q11EdgeS004G006082P08AtanRatio := by
  have hBridge1 : q11EdgeS004G006082P08AtanReduced = N3.frac (839638707675000000000) (1294910740172233637911) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G006082P08AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G006082P08AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G006082P08AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G006082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1294910740172233637911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5179642960688934551644 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((839638707675000000000 : Int) * 4 - (3 : Int) * 1294910740172233637911) * (5179642960688934551644 : Int) = (-526177389816700913733 : Int) * 1294910740172233637911 * 4 := rfl
  have hBridge16 : (q11EdgeS004G006082P08AtanReduced - ((q11EdgeS004G006082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (-526177389816700913733) (5179642960688934551644) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1294910740172233637911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1294910740172233637911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (839638707675000000000 : Int) * (3 : Int) * (1294910740172233637911 : Int) = (629729030756250000000 : Int) * 1294910740172233637911 * 4 := rfl
  have hBridge22 : (q11EdgeS004G006082P08AtanReduced * ((q11EdgeS004G006082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (629729030756250000000) (1294910740172233637911) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1294910740172233637911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1294910740172233637911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1294910740172233637911 + (629729030756250000000 : Int) * 1) * (1294910740172233637911 : Int) = (1924639770928483637911 : Int) * 1 * 1294910740172233637911 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G006082P08AtanReduced * ((q11EdgeS004G006082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1924639770928483637911) (1294910740172233637911) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5179642960688934551644 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1294910740172233637911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7698559083713934551644 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1924639770928483637911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-526177389816700913733 : Int) * 1294910740172233637911 * (7698559083713934551644 : Int) = (-526177389816700913733 : Int) * 5179642960688934551644 * (1924639770928483637911 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G006082P08AtanReduced - ((q11EdgeS004G006082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G006082P08AtanReduced * ((q11EdgeS004G006082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-526177389816700913733) (7698559083713934551644) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G006082P08AtanRatio = N3.frac (-526177389816700913733) (7698559083713934551644) := rfl
  have hInt35 : (7698559083713934551644 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (7698559083713934551644 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-526177389816700913733 : Int) * 7698559083713934551644 = (-526177389816700913733 : Int) * 7698559083713934551644 := rfl
  have hBridge38 : ((q11EdgeS004G006082P08AtanReduced - ((q11EdgeS004G006082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G006082P08AtanReduced * ((q11EdgeS004G006082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G006082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G006082P08AtanDown_exact : rdn q11EdgeS004G006082P08AtanRatio = q11EdgeS004G006082P08AtanDown := by
  have hBridge1 : q11EdgeS004G006082P08AtanRatio = N3.frac (-526177389816700913733) (7698559083713934551644) := rfl
  have hInt2 : 0 < (7698559083713934551644 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-75148888524 : Int) * 7698559083713934551644 ≤ (-526177389816700913733 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1158343598209494285648 rfl
  have hInt4 : (-526177389816700913733 : Int) * 1099511627776 < ((-75148888524 : Int)+1) * 7698559083713934551644 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6540215485504440265995 rfl
  have hBridge5 : (rdn q11EdgeS004G006082P08AtanRatio) = N3.frac (-75148888524) 1099511627776 := root129_rdn_cert (-75148888524 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G006082P08AtanDown = N3.frac (-18787222131) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-75148888524 : Int) * 274877906944 = (-18787222131 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G006082P08AtanRatio) = q11EdgeS004G006082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G006082P08AtanUp_exact : rup q11EdgeS004G006082P08AtanRatio = q11EdgeS004G006082P08AtanUp := by
  have hBridge1 : q11EdgeS004G006082P08AtanRatio = N3.frac (-526177389816700913733) (7698559083713934551644) := rfl
  have hInt2 : 0 < (7698559083713934551644 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-75148888523 : Int)-1) * 7698559083713934551644 < (-526177389816700913733 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1158343598209494285647 rfl
  have hInt4 : (-526177389816700913733 : Int) * 1099511627776 ≤ (-75148888523 : Int) * 7698559083713934551644 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6540215485504440265996 rfl
  have hBridge5 : (rup q11EdgeS004G006082P08AtanRatio) = N3.frac (-75148888523) 1099511627776 := root129_rup_cert (-75148888523 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G006082P08AtanUp = N3.frac (-75148888523) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-75148888523 : Int) * 1099511627776 = (-75148888523 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G006082P08AtanRatio) = q11EdgeS004G006082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G006082P08AtanH0 : Rat := ((946638568746380473113747337925974792819723620254131713416518014316504224557625261974024715453126713450132300260598917 : Rat) / (385 * 2 ^ 380))
def q11EdgeS004G006082P08AtanH1 : Rat := ((12513088237521999659935768016295190206736859785365363973906754577422113833338225062055633361289 : Rat) / (1155 * 2 ^ 304))
def q11EdgeS004G006082P08AtanH2 : Rat := ((33104228017216847680017361623894281041881409201633104603911734635802037 : Rat) / (385 * 2 ^ 228))
def q11EdgeS004G006082P08AtanH3 : Rat := ((62571603440773658587731456184103477978840289015 : Rat) / (77 * 2 ^ 152))
def q11EdgeS004G006082P08AtanH4 : Rat := ((827959863546461731980047 : Rat) / (99 * 2 ^ 76))
def q11EdgeS004G006082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G006082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G006082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G006082P08AtanP1 : Rat := ((352959715399536181161 : Rat) / (1 * 2 ^ 76))
def q11EdgeS004G006082P08AtanP2 : Rat := ((124580560694921578429179018286715411307921 : Rat) / (1 * 2 ^ 152))
def q11EdgeS004G006082P08AtanP3 : Rat := ((43971919247194163736658317790427397920052833814487152610276281 : Rat) / (1 * 2 ^ 228))
def q11EdgeS004G006082P08AtanP4 : Rat := ((15520316103061039276498085043320098451527151095107811862080987884626313235877342241 : Rat) / (1 * 2 ^ 304))
def q11EdgeS004G006082P08AtanP5 : Rat := ((5478046354647262876865151229951899878760487953132898586158939051630850723161899344137843249375373721801 : Rat) / (1 * 2 ^ 380))
def q11EdgeS004G006082P08AtanP6 : Rat := ((1933529682281764551307108346579707142493560620475305493066225919394633996526708998391340549106510260703630462120563151190961 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS004G006082P08AtanH6_exact : hsum (-q11EdgeS004G006082P08AtanDown ^ 2) 6 0 = q11EdgeS004G006082P08AtanH6 := by
  have hBridge1 : q11EdgeS004G006082P08AtanDown = N3.frac (-18787222131) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-18787222131 : Int) * (-18787222131 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (352959715399536181161 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G006082P08AtanDown * q11EdgeS004G006082P08AtanDown) = N3.frac (352959715399536181161) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P08AtanDown ^ 2) = (q11EdgeS004G006082P08AtanDown * q11EdgeS004G006082P08AtanDown) := pow_two q11EdgeS004G006082P08AtanDown
  have hBridge8 : (q11EdgeS004G006082P08AtanDown ^ 2) = N3.frac (352959715399536181161) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G006082P08AtanDown ^ 2)) = N3.frac (-352959715399536181161) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (352959715399536181161) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G006082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G006082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G006082P08AtanH5_exact : hsum (-q11EdgeS004G006082P08AtanDown ^ 2) 5 1 = q11EdgeS004G006082P08AtanH5 := by
  have hBridge1 : q11EdgeS004G006082P08AtanDown = N3.frac (-18787222131) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-18787222131 : Int) * (-18787222131 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (352959715399536181161 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G006082P08AtanDown * q11EdgeS004G006082P08AtanDown) = N3.frac (352959715399536181161) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P08AtanDown ^ 2) = (q11EdgeS004G006082P08AtanDown * q11EdgeS004G006082P08AtanDown) := pow_two q11EdgeS004G006082P08AtanDown
  have hBridge8 : (q11EdgeS004G006082P08AtanDown ^ 2) = N3.frac (352959715399536181161) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G006082P08AtanDown ^ 2)) = N3.frac (-352959715399536181161) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (352959715399536181161) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G006082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G006082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-352959715399536181161 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G006082P08AtanDown ^ 2)) * q11EdgeS004G006082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G006082P08AtanDown ^ 2)) * q11EdgeS004G006082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G006082P08AtanDown ^ 2)) * q11EdgeS004G006082P08AtanH6)) = q11EdgeS004G006082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G006082P08AtanDown ^ 2) 5 0 q11EdgeS004G006082P08AtanH6 q11EdgeS004G006082P08AtanH5 q11EdgeS004G006082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_4b480bf54b23a777 : q11EdgeS004G006082P08AtanH4 = N3.frac (827959863546461731980047) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G006082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082P08AtanH4_exact : hsum (-q11EdgeS004G006082P08AtanDown ^ 2) 4 2 = q11EdgeS004G006082P08AtanH4 := by
  have hBridge1 : q11EdgeS004G006082P08AtanDown = N3.frac (-18787222131) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-18787222131 : Int) * (-18787222131 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (352959715399536181161 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G006082P08AtanDown * q11EdgeS004G006082P08AtanDown) = N3.frac (352959715399536181161) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P08AtanDown ^ 2) = (q11EdgeS004G006082P08AtanDown * q11EdgeS004G006082P08AtanDown) := pow_two q11EdgeS004G006082P08AtanDown
  have hBridge8 : (q11EdgeS004G006082P08AtanDown ^ 2) = N3.frac (352959715399536181161) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G006082P08AtanDown ^ 2)) = N3.frac (-352959715399536181161) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (352959715399536181161) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G006082P08AtanH4 = N3.frac (827959863546461731980047) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_4b480bf54b23a777
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G006082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-352959715399536181161 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-352959715399536181161 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G006082P08AtanDown ^ 2)) * q11EdgeS004G006082P08AtanH5) = N3.frac (-352959715399536181161) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-352959715399536181161 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (827959863546461731980047 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G006082P08AtanDown ^ 2)) * q11EdgeS004G006082P08AtanH5)) = N3.frac (827959863546461731980047) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (827959863546461731980047 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (827959863546461731980047 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G006082P08AtanDown ^ 2)) * q11EdgeS004G006082P08AtanH5)) = q11EdgeS004G006082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G006082P08AtanDown ^ 2) 4 1 q11EdgeS004G006082P08AtanH5 q11EdgeS004G006082P08AtanH4 q11EdgeS004G006082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_3f620e97ab25566c : q11EdgeS004G006082P08AtanH3 = N3.frac (62571603440773658587731456184103477978840289015) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G006082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082P08AtanH3_exact : hsum (-q11EdgeS004G006082P08AtanDown ^ 2) 3 3 = q11EdgeS004G006082P08AtanH3 := by
  have hBridge1 : q11EdgeS004G006082P08AtanDown = N3.frac (-18787222131) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-18787222131 : Int) * (-18787222131 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (352959715399536181161 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G006082P08AtanDown * q11EdgeS004G006082P08AtanDown) = N3.frac (352959715399536181161) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P08AtanDown ^ 2) = (q11EdgeS004G006082P08AtanDown * q11EdgeS004G006082P08AtanDown) := pow_two q11EdgeS004G006082P08AtanDown
  have hBridge8 : (q11EdgeS004G006082P08AtanDown ^ 2) = N3.frac (352959715399536181161) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G006082P08AtanDown ^ 2)) = N3.frac (-352959715399536181161) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (352959715399536181161) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G006082P08AtanH3 = N3.frac (62571603440773658587731456184103477978840289015) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_3f620e97ab25566c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G006082P08AtanH4 = N3.frac (827959863546461731980047) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_4b480bf54b23a777
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-352959715399536181161 : Int) * (827959863546461731980047 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-32470719755510882690446638810615431714366063 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G006082P08AtanDown ^ 2)) * q11EdgeS004G006082P08AtanH4) = N3.frac (-32470719755510882690446638810615431714366063) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-32470719755510882690446638810615431714366063 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62571603440773658587731456184103477978840289015 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G006082P08AtanDown ^ 2)) * q11EdgeS004G006082P08AtanH4)) = N3.frac (62571603440773658587731456184103477978840289015) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62571603440773658587731456184103477978840289015 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62571603440773658587731456184103477978840289015 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G006082P08AtanDown ^ 2)) * q11EdgeS004G006082P08AtanH4)) = q11EdgeS004G006082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G006082P08AtanDown ^ 2) 3 2 q11EdgeS004G006082P08AtanH4 q11EdgeS004G006082P08AtanH3 q11EdgeS004G006082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f83f4061c4639df3 : q11EdgeS004G006082P08AtanH2 = N3.frac (33104228017216847680017361623894281041881409201633104603911734635802037) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G006082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082P08AtanH2_exact : hsum (-q11EdgeS004G006082P08AtanDown ^ 2) 2 4 = q11EdgeS004G006082P08AtanH2 := by
  have hBridge1 : q11EdgeS004G006082P08AtanDown = N3.frac (-18787222131) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-18787222131 : Int) * (-18787222131 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (352959715399536181161 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G006082P08AtanDown * q11EdgeS004G006082P08AtanDown) = N3.frac (352959715399536181161) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P08AtanDown ^ 2) = (q11EdgeS004G006082P08AtanDown * q11EdgeS004G006082P08AtanDown) := pow_two q11EdgeS004G006082P08AtanDown
  have hBridge8 : (q11EdgeS004G006082P08AtanDown ^ 2) = N3.frac (352959715399536181161) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G006082P08AtanDown ^ 2)) = N3.frac (-352959715399536181161) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (352959715399536181161) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G006082P08AtanH2 = N3.frac (33104228017216847680017361623894281041881409201633104603911734635802037) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_f83f4061c4639df3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G006082P08AtanH3 = N3.frac (62571603440773658587731456184103477978840289015) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_3f620e97ab25566c
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-352959715399536181161 : Int) * (62571603440773658587731456184103477978840289015 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-22085255342548109402480192662780789607910545387376138561582638246415 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G006082P08AtanDown ^ 2)) * q11EdgeS004G006082P08AtanH3) = N3.frac (-22085255342548109402480192662780789607910545387376138561582638246415) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-22085255342548109402480192662780789607910545387376138561582638246415 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (33104228017216847680017361623894281041881409201633104603911734635802037 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G006082P08AtanDown ^ 2)) * q11EdgeS004G006082P08AtanH3)) = N3.frac (33104228017216847680017361623894281041881409201633104603911734635802037) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (33104228017216847680017361623894281041881409201633104603911734635802037 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (33104228017216847680017361623894281041881409201633104603911734635802037 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G006082P08AtanDown ^ 2)) * q11EdgeS004G006082P08AtanH3)) = q11EdgeS004G006082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G006082P08AtanDown ^ 2) 2 3 q11EdgeS004G006082P08AtanH3 q11EdgeS004G006082P08AtanH2 q11EdgeS004G006082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a49dd34ffaddd990 : q11EdgeS004G006082P08AtanH1 = N3.frac (12513088237521999659935768016295190206736859785365363973906754577422113833338225062055633361289) (((1155 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G006082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082P08AtanH1_exact : hsum (-q11EdgeS004G006082P08AtanDown ^ 2) 1 5 = q11EdgeS004G006082P08AtanH1 := by
  have hBridge1 : q11EdgeS004G006082P08AtanDown = N3.frac (-18787222131) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-18787222131 : Int) * (-18787222131 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (352959715399536181161 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G006082P08AtanDown * q11EdgeS004G006082P08AtanDown) = N3.frac (352959715399536181161) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P08AtanDown ^ 2) = (q11EdgeS004G006082P08AtanDown * q11EdgeS004G006082P08AtanDown) := pow_two q11EdgeS004G006082P08AtanDown
  have hBridge8 : (q11EdgeS004G006082P08AtanDown ^ 2) = N3.frac (352959715399536181161) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G006082P08AtanDown ^ 2)) = N3.frac (-352959715399536181161) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (352959715399536181161) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G006082P08AtanH1 = N3.frac (12513088237521999659935768016295190206736859785365363973906754577422113833338225062055633361289) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_a49dd34ffaddd990
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G006082P08AtanH2 = N3.frac (33104228017216847680017361623894281041881409201633104603911734635802037) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_f83f4061c4639df3
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-352959715399536181161 : Int) * (33104228017216847680017361623894281041881409201633104603911734635802037 : Int) * (((385 * 2 ^ 304 : Nat) : Int) : Int) = (-11684458899478210492619141435526421780061839872267776670623530200291657734643016011364824957 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G006082P08AtanDown ^ 2)) * q11EdgeS004G006082P08AtanH2) = N3.frac (-11684458899478210492619141435526421780061839872267776670623530200291657734643016011364824957) (((385 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 304 : Nat) : Int) + (-11684458899478210492619141435526421780061839872267776670623530200291657734643016011364824957 : Int) * 3) * (((1155 * 2 ^ 304 : Nat) : Int) : Int) = (12513088237521999659935768016295190206736859785365363973906754577422113833338225062055633361289 : Int) * 3 * ((385 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G006082P08AtanDown ^ 2)) * q11EdgeS004G006082P08AtanH2)) = N3.frac (12513088237521999659935768016295190206736859785365363973906754577422113833338225062055633361289) (((1155 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (12513088237521999659935768016295190206736859785365363973906754577422113833338225062055633361289 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) = (12513088237521999659935768016295190206736859785365363973906754577422113833338225062055633361289 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G006082P08AtanDown ^ 2)) * q11EdgeS004G006082P08AtanH2)) = q11EdgeS004G006082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G006082P08AtanDown ^ 2) 1 4 q11EdgeS004G006082P08AtanH2 q11EdgeS004G006082P08AtanH1 q11EdgeS004G006082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_4092aa6a4036d43f : q11EdgeS004G006082P08AtanH0 = N3.frac (946638568746380473113747337925974792819723620254131713416518014316504224557625261974024715453126713450132300260598917) (((385 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G006082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082P08AtanH0_exact : hsum (-q11EdgeS004G006082P08AtanDown ^ 2) 0 6 = q11EdgeS004G006082P08AtanH0 := by
  have hBridge1 : q11EdgeS004G006082P08AtanDown = N3.frac (-18787222131) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-18787222131 : Int) * (-18787222131 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (352959715399536181161 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G006082P08AtanDown * q11EdgeS004G006082P08AtanDown) = N3.frac (352959715399536181161) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P08AtanDown ^ 2) = (q11EdgeS004G006082P08AtanDown * q11EdgeS004G006082P08AtanDown) := pow_two q11EdgeS004G006082P08AtanDown
  have hBridge8 : (q11EdgeS004G006082P08AtanDown ^ 2) = N3.frac (352959715399536181161) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G006082P08AtanDown ^ 2)) = N3.frac (-352959715399536181161) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (352959715399536181161) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G006082P08AtanH0 = N3.frac (946638568746380473113747337925974792819723620254131713416518014316504224557625261974024715453126713450132300260598917) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_4092aa6a4036d43f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G006082P08AtanH1 = N3.frac (12513088237521999659935768016295190206736859785365363973906754577422113833338225062055633361289) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_a49dd34ffaddd990
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-352959715399536181161 : Int) * (12513088237521999659935768016295190206736859785365363973906754577422113833338225062055633361289 : Int) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (-1472205354361682931717064483730914365007605941443097030987795723158455569026368363131066305041569156777185756158843 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G006082P08AtanDown ^ 2)) * q11EdgeS004G006082P08AtanH1) = N3.frac (-1472205354361682931717064483730914365007605941443097030987795723158455569026368363131066305041569156777185756158843) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 380 : Nat) : Int) + (-1472205354361682931717064483730914365007605941443097030987795723158455569026368363131066305041569156777185756158843 : Int) * 1) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (946638568746380473113747337925974792819723620254131713416518014316504224557625261974024715453126713450132300260598917 : Int) * 1 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G006082P08AtanDown ^ 2)) * q11EdgeS004G006082P08AtanH1)) = N3.frac (946638568746380473113747337925974792819723620254131713416518014316504224557625261974024715453126713450132300260598917) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (946638568746380473113747337925974792819723620254131713416518014316504224557625261974024715453126713450132300260598917 : Int) * ((385 * 2 ^ 380 : Nat) : Int) = (946638568746380473113747337925974792819723620254131713416518014316504224557625261974024715453126713450132300260598917 : Int) * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G006082P08AtanDown ^ 2)) * q11EdgeS004G006082P08AtanH1)) = q11EdgeS004G006082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G006082P08AtanDown ^ 2) 0 5 q11EdgeS004G006082P08AtanH1 q11EdgeS004G006082P08AtanH0 q11EdgeS004G006082P08AtanH1_exact hBridge33
theorem q11EdgeS004G006082P08AtanP0_exact : (q11EdgeS004G006082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G006082P08AtanP0 := by
  have hBridge1 : q11EdgeS004G006082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G006082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_dacfebdcf3361652 : q11EdgeS004G006082P08AtanP1 = N3.frac (352959715399536181161) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G006082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082P08AtanP1_exact : (q11EdgeS004G006082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G006082P08AtanP1 := by
  have hBridge1 : q11EdgeS004G006082P08AtanP1 = N3.frac (352959715399536181161) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_dacfebdcf3361652
  have hBridge2 : q11EdgeS004G006082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G006082P08AtanDown = N3.frac (-18787222131) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-18787222131 : Int) * (-18787222131 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (352959715399536181161 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G006082P08AtanDown * q11EdgeS004G006082P08AtanDown) = N3.frac (352959715399536181161) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082P08AtanDown ^ 2) = (q11EdgeS004G006082P08AtanDown * q11EdgeS004G006082P08AtanDown) := pow_two q11EdgeS004G006082P08AtanDown
  have hBridge10 : (q11EdgeS004G006082P08AtanDown ^ 2) = N3.frac (352959715399536181161) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (352959715399536181161 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (352959715399536181161 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G006082P08AtanP0 * (q11EdgeS004G006082P08AtanDown ^ 2)) = N3.frac (352959715399536181161) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (352959715399536181161 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (352959715399536181161 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G006082P08AtanP0 * (q11EdgeS004G006082P08AtanDown ^ 2)) = q11EdgeS004G006082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082P08AtanDown ^ 2) 0 q11EdgeS004G006082P08AtanP0 q11EdgeS004G006082P08AtanP1 q11EdgeS004G006082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9ab6103350b6a3ee : q11EdgeS004G006082P08AtanP2 = N3.frac (124580560694921578429179018286715411307921) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G006082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082P08AtanP2_exact : (q11EdgeS004G006082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G006082P08AtanP2 := by
  have hBridge1 : q11EdgeS004G006082P08AtanP2 = N3.frac (124580560694921578429179018286715411307921) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_9ab6103350b6a3ee
  have hBridge2 : q11EdgeS004G006082P08AtanP1 = N3.frac (352959715399536181161) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_dacfebdcf3361652
  have hBridge3 : q11EdgeS004G006082P08AtanDown = N3.frac (-18787222131) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-18787222131 : Int) * (-18787222131 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (352959715399536181161 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G006082P08AtanDown * q11EdgeS004G006082P08AtanDown) = N3.frac (352959715399536181161) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082P08AtanDown ^ 2) = (q11EdgeS004G006082P08AtanDown * q11EdgeS004G006082P08AtanDown) := pow_two q11EdgeS004G006082P08AtanDown
  have hBridge10 : (q11EdgeS004G006082P08AtanDown ^ 2) = N3.frac (352959715399536181161) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (352959715399536181161 : Int) * (352959715399536181161 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (124580560694921578429179018286715411307921 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G006082P08AtanP1 * (q11EdgeS004G006082P08AtanDown ^ 2)) = N3.frac (124580560694921578429179018286715411307921) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (124580560694921578429179018286715411307921 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (124580560694921578429179018286715411307921 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G006082P08AtanP1 * (q11EdgeS004G006082P08AtanDown ^ 2)) = q11EdgeS004G006082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082P08AtanDown ^ 2) 1 q11EdgeS004G006082P08AtanP1 q11EdgeS004G006082P08AtanP2 q11EdgeS004G006082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_4db25616cc30457f : q11EdgeS004G006082P08AtanP3 = N3.frac (43971919247194163736658317790427397920052833814487152610276281) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G006082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082P08AtanP3_exact : (q11EdgeS004G006082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G006082P08AtanP3 := by
  have hBridge1 : q11EdgeS004G006082P08AtanP3 = N3.frac (43971919247194163736658317790427397920052833814487152610276281) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_4db25616cc30457f
  have hBridge2 : q11EdgeS004G006082P08AtanP2 = N3.frac (124580560694921578429179018286715411307921) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_9ab6103350b6a3ee
  have hBridge3 : q11EdgeS004G006082P08AtanDown = N3.frac (-18787222131) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-18787222131 : Int) * (-18787222131 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (352959715399536181161 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G006082P08AtanDown * q11EdgeS004G006082P08AtanDown) = N3.frac (352959715399536181161) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082P08AtanDown ^ 2) = (q11EdgeS004G006082P08AtanDown * q11EdgeS004G006082P08AtanDown) := pow_two q11EdgeS004G006082P08AtanDown
  have hBridge10 : (q11EdgeS004G006082P08AtanDown ^ 2) = N3.frac (352959715399536181161) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (124580560694921578429179018286715411307921 : Int) * (352959715399536181161 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (43971919247194163736658317790427397920052833814487152610276281 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G006082P08AtanP2 * (q11EdgeS004G006082P08AtanDown ^ 2)) = N3.frac (43971919247194163736658317790427397920052833814487152610276281) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (43971919247194163736658317790427397920052833814487152610276281 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (43971919247194163736658317790427397920052833814487152610276281 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G006082P08AtanP2 * (q11EdgeS004G006082P08AtanDown ^ 2)) = q11EdgeS004G006082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082P08AtanDown ^ 2) 2 q11EdgeS004G006082P08AtanP2 q11EdgeS004G006082P08AtanP3 q11EdgeS004G006082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_766957ad95a0539b : q11EdgeS004G006082P08AtanP4 = N3.frac (15520316103061039276498085043320098451527151095107811862080987884626313235877342241) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G006082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082P08AtanP4_exact : (q11EdgeS004G006082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G006082P08AtanP4 := by
  have hBridge1 : q11EdgeS004G006082P08AtanP4 = N3.frac (15520316103061039276498085043320098451527151095107811862080987884626313235877342241) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_766957ad95a0539b
  have hBridge2 : q11EdgeS004G006082P08AtanP3 = N3.frac (43971919247194163736658317790427397920052833814487152610276281) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_4db25616cc30457f
  have hBridge3 : q11EdgeS004G006082P08AtanDown = N3.frac (-18787222131) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-18787222131 : Int) * (-18787222131 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (352959715399536181161 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G006082P08AtanDown * q11EdgeS004G006082P08AtanDown) = N3.frac (352959715399536181161) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082P08AtanDown ^ 2) = (q11EdgeS004G006082P08AtanDown * q11EdgeS004G006082P08AtanDown) := pow_two q11EdgeS004G006082P08AtanDown
  have hBridge10 : (q11EdgeS004G006082P08AtanDown ^ 2) = N3.frac (352959715399536181161) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (43971919247194163736658317790427397920052833814487152610276281 : Int) * (352959715399536181161 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (15520316103061039276498085043320098451527151095107811862080987884626313235877342241 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G006082P08AtanP3 * (q11EdgeS004G006082P08AtanDown ^ 2)) = N3.frac (15520316103061039276498085043320098451527151095107811862080987884626313235877342241) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15520316103061039276498085043320098451527151095107811862080987884626313235877342241 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (15520316103061039276498085043320098451527151095107811862080987884626313235877342241 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G006082P08AtanP3 * (q11EdgeS004G006082P08AtanDown ^ 2)) = q11EdgeS004G006082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082P08AtanDown ^ 2) 3 q11EdgeS004G006082P08AtanP3 q11EdgeS004G006082P08AtanP4 q11EdgeS004G006082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_9940c92af2a337fb : q11EdgeS004G006082P08AtanP5 = N3.frac (5478046354647262876865151229951899878760487953132898586158939051630850723161899344137843249375373721801) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G006082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082P08AtanP5_exact : (q11EdgeS004G006082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G006082P08AtanP5 := by
  have hBridge1 : q11EdgeS004G006082P08AtanP5 = N3.frac (5478046354647262876865151229951899878760487953132898586158939051630850723161899344137843249375373721801) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_9940c92af2a337fb
  have hBridge2 : q11EdgeS004G006082P08AtanP4 = N3.frac (15520316103061039276498085043320098451527151095107811862080987884626313235877342241) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_766957ad95a0539b
  have hBridge3 : q11EdgeS004G006082P08AtanDown = N3.frac (-18787222131) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-18787222131 : Int) * (-18787222131 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (352959715399536181161 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G006082P08AtanDown * q11EdgeS004G006082P08AtanDown) = N3.frac (352959715399536181161) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082P08AtanDown ^ 2) = (q11EdgeS004G006082P08AtanDown * q11EdgeS004G006082P08AtanDown) := pow_two q11EdgeS004G006082P08AtanDown
  have hBridge10 : (q11EdgeS004G006082P08AtanDown ^ 2) = N3.frac (352959715399536181161) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15520316103061039276498085043320098451527151095107811862080987884626313235877342241 : Int) * (352959715399536181161 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (5478046354647262876865151229951899878760487953132898586158939051630850723161899344137843249375373721801 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G006082P08AtanP4 * (q11EdgeS004G006082P08AtanDown ^ 2)) = N3.frac (5478046354647262876865151229951899878760487953132898586158939051630850723161899344137843249375373721801) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5478046354647262876865151229951899878760487953132898586158939051630850723161899344137843249375373721801 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (5478046354647262876865151229951899878760487953132898586158939051630850723161899344137843249375373721801 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G006082P08AtanP4 * (q11EdgeS004G006082P08AtanDown ^ 2)) = q11EdgeS004G006082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082P08AtanDown ^ 2) 4 q11EdgeS004G006082P08AtanP4 q11EdgeS004G006082P08AtanP5 q11EdgeS004G006082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ea0c56204723383f : q11EdgeS004G006082P08AtanP6 = N3.frac (1933529682281764551307108346579707142493560620475305493066225919394633996526708998391340549106510260703630462120563151190961) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS004G006082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082P08AtanP6_exact : (q11EdgeS004G006082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G006082P08AtanP6 := by
  have hBridge1 : q11EdgeS004G006082P08AtanP6 = N3.frac (1933529682281764551307108346579707142493560620475305493066225919394633996526708998391340549106510260703630462120563151190961) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_ea0c56204723383f
  have hBridge2 : q11EdgeS004G006082P08AtanP5 = N3.frac (5478046354647262876865151229951899878760487953132898586158939051630850723161899344137843249375373721801) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_9940c92af2a337fb
  have hBridge3 : q11EdgeS004G006082P08AtanDown = N3.frac (-18787222131) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-18787222131 : Int) * (-18787222131 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (352959715399536181161 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G006082P08AtanDown * q11EdgeS004G006082P08AtanDown) = N3.frac (352959715399536181161) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082P08AtanDown ^ 2) = (q11EdgeS004G006082P08AtanDown * q11EdgeS004G006082P08AtanDown) := pow_two q11EdgeS004G006082P08AtanDown
  have hBridge10 : (q11EdgeS004G006082P08AtanDown ^ 2) = N3.frac (352959715399536181161) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5478046354647262876865151229951899878760487953132898586158939051630850723161899344137843249375373721801 : Int) * (352959715399536181161 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (1933529682281764551307108346579707142493560620475305493066225919394633996526708998391340549106510260703630462120563151190961 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G006082P08AtanP5 * (q11EdgeS004G006082P08AtanDown ^ 2)) = N3.frac (1933529682281764551307108346579707142493560620475305493066225919394633996526708998391340549106510260703630462120563151190961) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1933529682281764551307108346579707142493560620475305493066225919394633996526708998391340549106510260703630462120563151190961 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (1933529682281764551307108346579707142493560620475305493066225919394633996526708998391340549106510260703630462120563151190961 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G006082P08AtanP5 * (q11EdgeS004G006082P08AtanDown ^ 2)) = q11EdgeS004G006082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082P08AtanDown ^ 2) 5 q11EdgeS004G006082P08AtanP5 q11EdgeS004G006082P08AtanP6 q11EdgeS004G006082P08AtanP5_exact hBridge19
def q11EdgeS004G006082P08AtanSeries : QI := ⟨((-17469070114940497073674846406076544122663262267523283266445172356424864406611805147275412965922619677558981174651317112774438837045681215498283009357571 : Rat) / (5005 * 2 ^ 494)), ((-17469070114707648122756716416684306563413578667718143991369497867867151759866948818055673855618165235724194972059072188087615157085068748705045267171581 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS004G006082P08AtanShifted : QI := ⟨((14043843885579309101308773678892500027126800938775235858894086828450384761562437169900618622524374940000886120932713458700742062217431041250926513237281428418472998509 : Rat) / (477313995361328125 * 2 ^ 494)), ((14043843885601515307742462735696715031945532134731929519155848167024286338354192545714139251796970703840096815630205023282280655050022628600949824418521981666747189651 : Rat) / (477313995361328125 * 2 ^ 494))⟩
def q11EdgeS004G006082P08AtanPositive : QI := ⟨((24304084139161514058944425515120144201648131792736937514378371241462359999593225171478772101082314034804325652578156136165265508250206972807266486418043089252920358509 : Rat) / (477313995361328125 * 2 ^ 494)), ((24304084139183720265500179817973824371451744974124215529017255499599059862400996801846394179986104540274021753883716273525358271319225436310350087585805813344616286611 : Rat) / (477313995361328125 * 2 ^ 494))⟩
def q11EdgeS004G006082P08AtanValue : QI := ⟨((1094604073571 : Rat) / 1099511627776), ((1094604073573 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_c1646977601ffa1b : q11EdgeS004G006082P08AtanSeries.lo = N3.frac (-17469070114940497073674846406076544122663262267523283266445172356424864406611805147275412965922619677558981174651317112774438837045681215498283009357571) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G006082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a3319f988d494a67 : q11EdgeS004G006082P08AtanSeries.hi = N3.frac (-17469070114707648122756716416684306563413578667718143991369497867867151759866948818055673855618165235724194972059072188087615157085068748705045267171581) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G006082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082P08AtanSeries_exact : atser q11EdgeS004G006082P08AtanRatio = q11EdgeS004G006082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G006082P08AtanRatio q11EdgeS004G006082P08AtanDown q11EdgeS004G006082P08AtanUp q11EdgeS004G006082P08AtanH0 q11EdgeS004G006082P08AtanP6 q11EdgeS004G006082P08AtanSeries
    q11EdgeS004G006082P08AtanDown_exact q11EdgeS004G006082P08AtanUp_exact q11EdgeS004G006082P08AtanH0_exact q11EdgeS004G006082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G006082P08AtanDown = N3.frac (-18787222131) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G006082P08AtanUp = N3.frac (-75148888523) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G006082P08AtanH0 = N3.frac (946638568746380473113747337925974792819723620254131713416518014316504224557625261974024715453126713450132300260598917) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_4092aa6a4036d43f
  have hBridge7 : q11EdgeS004G006082P08AtanP6 = N3.frac (1933529682281764551307108346579707142493560620475305493066225919394633996526708998391340549106510260703630462120563151190961) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_ea0c56204723383f
  have hInt8 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-18787222131 : Int) * 1 < (0 : Int) * 274877906944 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18787222130 rfl
  have hBridge11 : q11EdgeS004G006082P08AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-18787222131 : Int) * (946638568746380473113747337925974792819723620254131713416518014316504224557625261974024715453126713450132300260598917 : Int) * (((385 * 2 ^ 418 : Nat) : Int) : Int) = (-17784709068810164150628844467425209267410851491741863170487756859527203006164011006563069881301959884077620916333861040777032127 : Int) * 274877906944 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G006082P08AtanDown * q11EdgeS004G006082P08AtanH0) = N3.frac (-17784709068810164150628844467425209267410851491741863170487756859527203006164011006563069881301959884077620916333861040777032127) (((385 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G006082P08AtanDown) = N3.frac (18787222131) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-18787222131) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (18787222131 : Int) * (1933529682281764551307108346579707142493560620475305493066225919394633996526708998391340549106510260703630462120563151190961 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (36325651637909365556048190906477092182953792613983751098319666641496689942191564427174636562931521846069825849997201224237921506357891 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G006082P08AtanDown) * q11EdgeS004G006082P08AtanP6) = N3.frac (36325651637909365556048190906477092182953792613983751098319666641496689942191564427174636562931521846069825849997201224237921506357891) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (36325651637909365556048190906477092182953792613983751098319666641496689942191564427174636562931521846069825849997201224237921506357891 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (36325651637909365556048190906477092182953792613983751098319666641496689942191564427174636562931521846069825849997201224237921506357891 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G006082P08AtanDown) * q11EdgeS004G006082P08AtanP6) / (13 : Rat)) = N3.frac (36325651637909365556048190906477092182953792613983751098319666641496689942191564427174636562931521846069825849997201224237921506357891) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-17784709068810164150628844467425209267410851491741863170487756859527203006164011006563069881301959884077620916333861040777032127 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (36325651637909365556048190906477092182953792613983751098319666641496689942191564427174636562931521846069825849997201224237921506357891 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (-17469070114940497073674846406076544122663262267523283266445172356424864406611805147275412965922619677558981174651317112774438837045681215498283009357571 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G006082P08AtanDown * q11EdgeS004G006082P08AtanH0) - (((-q11EdgeS004G006082P08AtanDown) * q11EdgeS004G006082P08AtanP6) / (13 : Rat))) = N3.frac (-17469070114940497073674846406076544122663262267523283266445172356424864406611805147275412965922619677558981174651317112774438837045681215498283009357571) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-17784709068810164150628844467425209267410851491741863170487756859527203006164011006563069881301959884077620916333861040777032127 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (36325651637909365556048190906477092182953792613983751098319666641496689942191564427174636562931521846069825849997201224237921506357891 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (-17469070114940469102923085215865065965556264280162302392024859588936518700468491194824157478418010753088827717379495639008534339200738552298723113781501 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G006082P08AtanDown * q11EdgeS004G006082P08AtanH0) + (((-q11EdgeS004G006082P08AtanDown) * q11EdgeS004G006082P08AtanP6) / (13 : Rat))) = N3.frac (-17469070114940469102923085215865065965556264280162302392024859588936518700468491194824157478418010753088827717379495639008534339200738552298723113781501) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-75148888523 : Int) * 274877906944 - (-18787222131 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge44 : (q11EdgeS004G006082P08AtanUp - q11EdgeS004G006082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-17469070114940469102923085215865065965556264280162302392024859588936518700468491194824157478418010753088827717379495639008534339200738552298723113781501 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 494 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (-17469070114707648122756716416684306563413578667718143991369497867867151759866948818055673855618165235724194972059072188087615157085068748705045267171581 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G006082P08AtanDown * q11EdgeS004G006082P08AtanH0) + (((-q11EdgeS004G006082P08AtanDown) * q11EdgeS004G006082P08AtanP6) / (13 : Rat))) + (q11EdgeS004G006082P08AtanUp - q11EdgeS004G006082P08AtanDown)) = N3.frac (-17469070114707648122756716416684306563413578667718143991369497867867151759866948818055673855618165235724194972059072188087615157085068748705045267171581) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G006082P08AtanSeries.lo = N3.frac (-17469070114940497073674846406076544122663262267523283266445172356424864406611805147275412965922619677558981174651317112774438837045681215498283009357571) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c1646977601ffa1b
  have hBridge53 : q11EdgeS004G006082P08AtanSeries.hi = N3.frac (-17469070114707648122756716416684306563413578667718143991369497867867151759866948818055673855618165235724194972059072188087615157085068748705045267171581) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a3319f988d494a67
  have hInt54 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-17469070114940497073674846406076544122663262267523283266445172356424864406611805147275412965922619677558981174651317112774438837045681215498283009357571 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (-17469070114940497073674846406076544122663262267523283266445172356424864406611805147275412965922619677558981174651317112774438837045681215498283009357571 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G006082P08AtanDown * q11EdgeS004G006082P08AtanH0) - (((-q11EdgeS004G006082P08AtanDown) * q11EdgeS004G006082P08AtanP6) / (13 : Rat))) = q11EdgeS004G006082P08AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-17469070114707648122756716416684306563413578667718143991369497867867151759866948818055673855618165235724194972059072188087615157085068748705045267171581 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (-17469070114707648122756716416684306563413578667718143991369497867867151759866948818055673855618165235724194972059072188087615157085068748705045267171581 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G006082P08AtanDown * q11EdgeS004G006082P08AtanH0) + (((-q11EdgeS004G006082P08AtanDown) * q11EdgeS004G006082P08AtanP6) / (13 : Rat))) + (q11EdgeS004G006082P08AtanUp - q11EdgeS004G006082P08AtanDown)) = q11EdgeS004G006082P08AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_5730a404dd3c3654 : q11EdgeS004G006082P08AtanShifted.lo = N3.frac (14043843885579309101308773678892500027126800938775235858894086828450384761562437169900618622524374940000886120932713458700742062217431041250926513237281428418472998509) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G006082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8e0872300aa2db76 : q11EdgeS004G006082P08AtanShifted.hi = N3.frac (14043843885601515307742462735696715031945532134731929519155848167024286338354192545714139251796970703840096815630205023282280655050022628600949824418521981666747189651) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G006082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082P08AtanShifted_exact : atanS q11EdgeS004G006082P08AtanReduced = q11EdgeS004G006082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G006082P08AtanReduced q11EdgeS004G006082P08AtanRatio q11EdgeS004G006082P08AtanIndex q11EdgeS004G006082P08AtanSeries q11EdgeS004G006082P08AtanShifted
    q11EdgeS004G006082P08AtanIndex_exact q11EdgeS004G006082P08AtanRatio_exact q11EdgeS004G006082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G006082P08AtanSeries.lo = N3.frac (-17469070114940497073674846406076544122663262267523283266445172356424864406611805147275412965922619677558981174651317112774438837045681215498283009357571) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c1646977601ffa1b
  have hBridge9 : q11EdgeS004G006082P08AtanSeries.hi = N3.frac (-17469070114707648122756716416684306563413578667718143991369497867867151759866948818055673855618165235724194972059072188087615157085068748705045267171581) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a3319f988d494a67
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((643501108793284386802 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (-17469070114940497073674846406076544122663262267523283266445172356424864406611805147275412965922619677558981174651317112774438837045681215498283009357571 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (14043843885579309101308773678892500027126800938775235858894086828450384761562437169900618622524374940000886120932713458700742062217431041250926513237281428418472998509 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G006082P08AtanSeries.lo) = N3.frac (14043843885579309101308773678892500027126800938775235858894086828450384761562437169900618622524374940000886120932713458700742062217431041250926513237281428418472998509) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((643501108793284386803 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (-17469070114707648122756716416684306563413578667718143991369497867867151759866948818055673855618165235724194972059072188087615157085068748705045267171581 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (14043843885601515307742462735696715031945532134731929519155848167024286338354192545714139251796970703840096815630205023282280655050022628600949824418521981666747189651 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G006082P08AtanSeries.hi) = N3.frac (14043843885601515307742462735696715031945532134731929519155848167024286338354192545714139251796970703840096815630205023282280655050022628600949824418521981666747189651) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G006082P08AtanShifted.lo = N3.frac (14043843885579309101308773678892500027126800938775235858894086828450384761562437169900618622524374940000886120932713458700742062217431041250926513237281428418472998509) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5730a404dd3c3654
  have hBridge21 : q11EdgeS004G006082P08AtanShifted.hi = N3.frac (14043843885601515307742462735696715031945532134731929519155848167024286338354192545714139251796970703840096815630205023282280655050022628600949824418521981666747189651) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8e0872300aa2db76
  have hInt22 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (14043843885579309101308773678892500027126800938775235858894086828450384761562437169900618622524374940000886120932713458700742062217431041250926513237281428418472998509 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (14043843885579309101308773678892500027126800938775235858894086828450384761562437169900618622524374940000886120932713458700742062217431041250926513237281428418472998509 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G006082P08AtanSeries.lo) = q11EdgeS004G006082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (14043843885601515307742462735696715031945532134731929519155848167024286338354192545714139251796970703840096815630205023282280655050022628600949824418521981666747189651 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (14043843885601515307742462735696715031945532134731929519155848167024286338354192545714139251796970703840096815630205023282280655050022628600949824418521981666747189651 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G006082P08AtanSeries.hi) = q11EdgeS004G006082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G006082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_73bb2d8e98c49622 : q11EdgeS004G006082P08AtanPositive.lo = N3.frac (24304084139161514058944425515120144201648131792736937514378371241462359999593225171478772101082314034804325652578156136165265508250206972807266486418043089252920358509) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G006082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d12195d339e2c88e : q11EdgeS004G006082P08AtanPositive.hi = N3.frac (24304084139183720265500179817973824371451744974124215529017255499599059862400996801846394179986104540274021753883716273525358271319225436310350087585805813344616286611) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G006082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082P08AtanPositive_exact : atanP q11EdgeS004G006082P08AtanMagnitude = q11EdgeS004G006082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G006082P08AtanMagnitude q11EdgeS004G006082P08AtanReduced q11EdgeS004G006082P08AtanShifted q11EdgeS004G006082P08AtanPositive
    q11EdgeS004G006082P08AtanReduced_exact q11EdgeS004G006082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G006082P08AtanMagnitude = N3.frac (1294910740172233637911) (839638707675000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (839638707675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 839638707674999999999 rfl
  have hInt7 : (1 : Int) * 839638707675000000000 < (1294910740172233637911 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 455272032497233637910 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G006082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G006082P08AtanShifted.lo = N3.frac (14043843885579309101308773678892500027126800938775235858894086828450384761562437169900618622524374940000886120932713458700742062217431041250926513237281428418472998509) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5730a404dd3c3654
  have hBridge24 : q11EdgeS004G006082P08AtanShifted.hi = N3.frac (14043843885601515307742462735696715031945532134731929519155848167024286338354192545714139251796970703840096815630205023282280655050022628600949824418521981666747189651) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8e0872300aa2db76
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) - (14043843885601515307742462735696715031945532134731929519155848167024286338354192545714139251796970703840096815630205023282280655050022628600949824418521981666747189651 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (24304084139161514058944425515120144201648131792736937514378371241462359999593225171478772101082314034804325652578156136165265508250206972807266486418043089252920358509 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G006082P08AtanShifted.hi) = N3.frac (24304084139161514058944425515120144201648131792736937514378371241462359999593225171478772101082314034804325652578156136165265508250206972807266486418043089252920358509) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) - (14043843885579309101308773678892500027126800938775235858894086828450384761562437169900618622524374940000886120932713458700742062217431041250926513237281428418472998509 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (24304084139183720265500179817973824371451744974124215529017255499599059862400996801846394179986104540274021753883716273525358271319225436310350087585805813344616286611 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G006082P08AtanShifted.lo) = N3.frac (24304084139183720265500179817973824371451744974124215529017255499599059862400996801846394179986104540274021753883716273525358271319225436310350087585805813344616286611) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G006082P08AtanPositive.lo = N3.frac (24304084139161514058944425515120144201648131792736937514378371241462359999593225171478772101082314034804325652578156136165265508250206972807266486418043089252920358509) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_73bb2d8e98c49622
  have hBridge46 : q11EdgeS004G006082P08AtanPositive.hi = N3.frac (24304084139183720265500179817973824371451744974124215529017255499599059862400996801846394179986104540274021753883716273525358271319225436310350087585805813344616286611) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d12195d339e2c88e
  have hInt47 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (24304084139161514058944425515120144201648131792736937514378371241462359999593225171478772101082314034804325652578156136165265508250206972807266486418043089252920358509 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (24304084139161514058944425515120144201648131792736937514378371241462359999593225171478772101082314034804325652578156136165265508250206972807266486418043089252920358509 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G006082P08AtanShifted.hi) = q11EdgeS004G006082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (24304084139183720265500179817973824371451744974124215529017255499599059862400996801846394179986104540274021753883716273525358271319225436310350087585805813344616286611 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (24304084139183720265500179817973824371451744974124215529017255499599059862400996801846394179986104540274021753883716273525358271319225436310350087585805813344616286611 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G006082P08AtanShifted.lo) = q11EdgeS004G006082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G006082P08AtanValue_exact : atanI q11EdgeS004G006082P08AtanArgument = q11EdgeS004G006082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G006082P08AtanArgument q11EdgeS004G006082P08AtanMagnitude q11EdgeS004G006082P08AtanPositive q11EdgeS004G006082P08AtanValue
    q11EdgeS004G006082P08AtanMagnitude_exact q11EdgeS004G006082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G006082P08AtanArgument = N3.frac (1294910740172233637911) (839638707675000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (839638707675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 839638707674999999999 rfl
  have hInt7 : (0 : Int) * 839638707675000000000 ≤ (1294910740172233637911 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1294910740172233637911 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G006082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G006082P08AtanPositive.lo = N3.frac (24304084139161514058944425515120144201648131792736937514378371241462359999593225171478772101082314034804325652578156136165265508250206972807266486418043089252920358509) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_73bb2d8e98c49622
  have hBridge10 : q11EdgeS004G006082P08AtanPositive.hi = N3.frac (24304084139183720265500179817973824371451744974124215529017255499599059862400996801846394179986104540274021753883716273525358271319225436310350087585805813344616286611) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d12195d339e2c88e
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1094604073571 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) ≤ (24304084139161514058944425515120144201648131792736937514378371241462359999593225171478772101082314034804325652578156136165265508250206972807266486418043089252920358509 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 16143119060011333848555700934426944536053176413731011613999991406849749289484539638722395790619046215669342574531558086271247697135325853624775848986115145920082345984 rfl
  have hInt13 : (24304084139161514058944425515120144201648131792736937514378371241462359999593225171478772101082314034804325652578156136165265508250206972807266486418043089252920358509 : Int) * 1099511627776 < ((1094604073571 : Int)+1) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 8269930149881699148420696151689926339371407498828645589203259503970540636754408687374685530994668340041491472753817144340810300169108315059571543013884854079917654015 rfl
  have hBridge14 : (rdn q11EdgeS004G006082P08AtanPositive.lo) = N3.frac (1094604073571) 1099511627776 := root129_rdn_cert (1094604073571 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1094604073573 : Int)-1) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) < (24304084139183720265500179817973824371451744974124215529017255499599059862400996801846394179986104540274021753883716273525358271319225436310350087585805813344616286611 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 16146052166965796881745269301172884974004588234628541899141779376558326452023136574529122834484723446475933915499928240033177940704789200319195679182676137781164507135 rfl
  have hInt17 : (24304084139183720265500179817973824371451744974124215529017255499599059862400996801846394179986104540274021753883716273525358271319225436310350087585805813344616286611 : Int) * 1099511627776 ≤ (1094604073573 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 8266997042927236115231127784943985901419995677931115304061471534261963474215811751567958487128991109234900131785446990578880056599644968365151712817323862218835492864 rfl
  have hBridge18 : (rup q11EdgeS004G006082P08AtanPositive.hi) = N3.frac (1094604073573) 1099511627776 := root129_rup_cert (1094604073573 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G006082P08AtanValue.lo = N3.frac (1094604073571) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G006082P08AtanValue.hi = N3.frac (1094604073573) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1094604073571 : Int) * 1099511627776 = (1094604073571 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G006082P08AtanPositive.lo) = q11EdgeS004G006082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1094604073573 : Int) * 1099511627776 = (1094604073573 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G006082P08AtanPositive.hi) = q11EdgeS004G006082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G006082P08 : EV := ⟨⟨((-237270374943 : Rat) / 1099511627776), ((-237270374935 : Rat) / 1099511627776)⟩, ⟨((282013955305 : Rat) / 2199023255552), ((282013955317 : Rat) / 2199023255552)⟩, ⟨((1094604073571 : Rat) / 1099511627776), ((1094604073573 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G006082P08AtU_exact : edge q11EdgeS004G006082P08U q11EdgeS004G006082Y = q11EdgeS004G006082P08 := by
  refine q11Edge082_exact q11EdgeS004G006082P08U q11EdgeS004G006082Y q11EdgeS004G006082P08LogArgument q11EdgeS004G006082P08AtanArgument q11EdgeS004G006082P08LogValue q11EdgeS004G006082P08AtanValue q11EdgeS004G006082P08
    q11EdgeS004G006082P08LogArgument_exact q11EdgeS004G006082P08AtanArgument_exact q11EdgeS004G006082P08LogValue_exact q11EdgeS004G006082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G006082P08U = N3.frac (1294910740172233637911) (1357548392963695445000) := rfl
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
  have hInt18 : (0 : Int) * 1357548392963695445000 ≤ (1294910740172233637911 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1294910740172233637911 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G006082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (271509678592739089 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 271509678592739088 rfl
  have hInt22 : (0 : Int) * 271509678592739089 ≤ (167927741535000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 167927741535000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G006082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G006082P08LogValue.lo = N3.frac (282013955305) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G006082P08LogValue.hi = N3.frac (282013955317) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (282013955305 : Int) * (2199023255552 : Int) = (282013955305 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082P08LogValue.lo) = N3.frac (282013955305) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (282013955317 : Int) * (2199023255552 : Int) = (282013955317 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082P08LogValue.hi) = N3.frac (282013955317) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G006082P08AtanValue.lo = N3.frac (1094604073571) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G006082P08AtanValue.hi = N3.frac (1094604073573) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((282013955305 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1917009300247 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082P08LogValue.lo) - (1 : Rat)) = N3.frac (-1917009300247) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1357548392963695445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2985280486664411367208533360640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1294910740172233637911 : Int) * (-1917009300247 : Int) * (2985280486664411367208533360640000 : Int) = (-2482355931899898438470761280864017 : Int) * 1357548392963695445000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G006082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082P08LogValue.lo) - (1 : Rat))) = N3.frac (-2482355931899898438470761280864017) (2985280486664411367208533360640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (271509678592739089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4664500760413142761263333376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (167927741535000000 : Int) * (1094604073571 : Int) * (4664500760413142761263333376 : Int) = (2872099842965453319866953125 : Int) * 271509678592739089 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G006082Y * q11EdgeS004G006082P08AtanValue.lo) = N3.frac (2872099842965453319866953125) (4664500760413142761263333376) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2985280486664411367208533360640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4664500760413142761263333376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2985280486664411367208533360640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2482355931899898438470761280864017 : Int) * 4664500760413142761263333376 + (2872099842965453319866953125 : Int) * 2985280486664411367208533360640000) * (2985280486664411367208533360640000 : Int) = (-644212032402008313755911280864017 : Int) * 2985280486664411367208533360640000 * 4664500760413142761263333376 := rfl
  have hBridge57 : ((q11EdgeS004G006082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS004G006082Y * q11EdgeS004G006082P08AtanValue.lo)) = N3.frac (-644212032402008313755911280864017) (2985280486664411367208533360640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((282013955317 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1917009300235 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082P08LogValue.hi) - (1 : Rat)) = N3.frac (-1917009300235) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1357548392963695445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (597056097332882273441706672128000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1294910740172233637911 : Int) * (-1917009300235 : Int) * (597056097332882273441706672128000 : Int) = (-496471186376871901917738895441817 : Int) * 1357548392963695445000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G006082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082P08LogValue.hi) - (1 : Rat))) = N3.frac (-496471186376871901917738895441817) (597056097332882273441706672128000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (271509678592739089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4664500760413142761263333376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (167927741535000000 : Int) * (1094604073573 : Int) * (4664500760413142761263333376 : Int) = (2872099842970701061789921875 : Int) * 271509678592739089 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G006082Y * q11EdgeS004G006082P08AtanValue.hi) = N3.frac (2872099842970701061789921875) (4664500760413142761263333376) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (597056097332882273441706672128000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4664500760413142761263333376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (597056097332882273441706672128000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-496471186376871901917738895441817 : Int) * 4664500760413142761263333376 + (2872099842970701061789921875 : Int) * 597056097332882273441706672128000) * (597056097332882273441706672128000 : Int) = (-128842406476622166008628895441817 : Int) * 597056097332882273441706672128000 * 4664500760413142761263333376 := rfl
  have hBridge77 : ((q11EdgeS004G006082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS004G006082Y * q11EdgeS004G006082P08AtanValue.hi)) = N3.frac (-128842406476622166008628895441817) (597056097332882273441706672128000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2985280486664411367208533360640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-237270374943 : Int) * 2985280486664411367208533360640000 ≤ (-644212032402008313755911280864017 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1668980242713020983140187067383808 rfl
  have hInt80 : (-644212032402008313755911280864017 : Int) * 1099511627776 < ((-237270374943 : Int)+1) * 2985280486664411367208533360640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1316300243951390384068346293256191 rfl
  have hBridge81 : (rdn ((q11EdgeS004G006082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS004G006082Y * q11EdgeS004G006082P08AtanValue.lo))) = N3.frac (-237270374943) 1099511627776 := root129_rdn_cert (-237270374943 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (597056097332882273441706672128000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-237270374935 : Int)-1) * 597056097332882273441706672128000 < (-128842406476622166008628895441817 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 310003982791363546402264614699007 rfl
  have hInt84 : (-128842406476622166008628895441817 : Int) * 1099511627776 ≤ (-237270374935 : Int) * 597056097332882273441706672128000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 287052114541518727039442057428992 rfl
  have hBridge85 : (rup ((q11EdgeS004G006082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS004G006082Y * q11EdgeS004G006082P08AtanValue.hi))) = N3.frac (-237270374935) 1099511627776 := root129_rup_cert (-237270374935 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G006082P08.g.lo = N3.frac (-237270374943) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-237270374943 : Int) * 1099511627776 = (-237270374943 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G006082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS004G006082Y * q11EdgeS004G006082P08AtanValue.lo))) = q11EdgeS004G006082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G006082P08.g.hi = N3.frac (-237270374935) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-237270374935 : Int) * 1099511627776 = (-237270374935 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G006082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS004G006082Y * q11EdgeS004G006082P08AtanValue.hi))) = q11EdgeS004G006082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G006082P08.l.lo = N3.frac (282013955305) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (282013955305 : Int) * 2199023255552 = (282013955305 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082P08LogValue.lo) = q11EdgeS004G006082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G006082P08.l.hi = N3.frac (282013955317) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (282013955317 : Int) * 2199023255552 = (282013955317 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082P08LogValue.hi) = q11EdgeS004G006082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G006082P08.a.lo = N3.frac (1094604073571) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1094604073571 : Int) * 1099511627776 = (1094604073571 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G006082P08AtanValue.lo = q11EdgeS004G006082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G006082P08.a.hi = N3.frac (1094604073573) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1094604073573 : Int) * 1099511627776 = (1094604073573 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G006082P08AtanValue.hi = q11EdgeS004G006082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G006082P08_exact : edge (q11EdgeS004G006082X - pinnedEdge 8) q11EdgeS004G006082Y = q11EdgeS004G006082P08 := by
  rw [q11EdgeS004G006082P08U_exact]
  exact q11EdgeS004G006082P08AtU_exact

end Li2Lean.P0.Q11Data
end
