/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G012.Coordinates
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
def q11EdgeS002G012082P00U : Rat := ((2692973557333479260751 : Rat) / 1256312950191206245000)
def q11EdgeS002G012082P00LogArgument : Rat := ((7293488758119464747887535339965033449084001 : Rat) / 1578322228818132263465305328127000025000000)
def q11EdgeS002G012082P00AtanArgument : Rat := ((2692973557333479260751 : Rat) / 203426098675000000000)
theorem q11EdgeS002G012082P00U_exact : q11EdgeS002G012082X - pinnedEdge 0 = q11EdgeS002G012082P00U := by
  have hBridge1 : q11EdgeS002G012082X = N3.frac (3007051794881280822001) (1256312950191206245000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1256312950191206245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1256312950191206245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007051794881280822001 : Int) * 32 - (8 : Int) * 1256312950191206245000) * (1256312950191206245000 : Int) = (2692973557333479260751 : Int) * 1256312950191206245000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G012082X - pinnedEdge 0) = N3.frac (2692973557333479260751) (1256312950191206245000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G012082P00U = N3.frac (2692973557333479260751) (1256312950191206245000) := rfl
  have hInt9 : (1256312950191206245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1256312950191206245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2692973557333479260751 : Int) * 1256312950191206245000 = (2692973557333479260751 : Int) * 1256312950191206245000 := rfl
  have hBridge12 : (q11EdgeS002G012082X - pinnedEdge 0) = q11EdgeS002G012082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G012082P00LogArgument_exact : q11EdgeS002G012082P00U ^ 2 + q11EdgeS002G012082Y ^ 2 = q11EdgeS002G012082P00LogArgument := by
  have hBridge1 : q11EdgeS002G012082P00U = N3.frac (2692973557333479260751) (1256312950191206245000) := rfl
  have hInt2 : (1256312950191206245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1256312950191206245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1578322228818132263465305328127000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2692973557333479260751 : Int) * (2692973557333479260751 : Int) * (1578322228818132263465305328127000025000000 : Int) = (7252106580497333911131910339965033449084001 : Int) * 1256312950191206245000 * 1256312950191206245000 := rfl
  have hBridge6 : (q11EdgeS002G012082P00U * q11EdgeS002G012082P00U) = N3.frac (7252106580497333911131910339965033449084001) (1578322228818132263465305328127000025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P00U ^ 2) = (q11EdgeS002G012082P00U * q11EdgeS002G012082P00U) := pow_two q11EdgeS002G012082P00U
  have hBridge8 : (q11EdgeS002G012082P00U ^ 2) = N3.frac (7252106580497333911131910339965033449084001) (1578322228818132263465305328127000025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082Y = N3.frac (40685219735000000) (251262590038241249) := rfl
  have hInt10 : (251262590038241249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (251262590038241249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (63132889152725290538612213125080001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (40685219735000000 : Int) * (40685219735000000 : Int) * (63132889152725290538612213125080001 : Int) = (1655287104885233470225000000000000 : Int) * 251262590038241249 * 251262590038241249 := rfl
  have hBridge14 : (q11EdgeS002G012082Y * q11EdgeS002G012082Y) = N3.frac (1655287104885233470225000000000000) (63132889152725290538612213125080001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G012082Y ^ 2) = (q11EdgeS002G012082Y * q11EdgeS002G012082Y) := pow_two q11EdgeS002G012082Y
  have hBridge16 : (q11EdgeS002G012082Y ^ 2) = N3.frac (1655287104885233470225000000000000) (63132889152725290538612213125080001) := hBridge15.trans hBridge14
  have hInt17 : (1578322228818132263465305328127000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63132889152725290538612213125080001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1578322228818132263465305328127000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((7252106580497333911131910339965033449084001 : Int) * 63132889152725290538612213125080001 + (1655287104885233470225000000000000 : Int) * 1578322228818132263465305328127000025000000) * (1578322228818132263465305328127000025000000 : Int) = (7293488758119464747887535339965033449084001 : Int) * 1578322228818132263465305328127000025000000 * 63132889152725290538612213125080001 := rfl
  have hBridge21 : ((q11EdgeS002G012082P00U ^ 2) + (q11EdgeS002G012082Y ^ 2)) = N3.frac (7293488758119464747887535339965033449084001) (1578322228818132263465305328127000025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G012082P00LogArgument = N3.frac (7293488758119464747887535339965033449084001) (1578322228818132263465305328127000025000000) := rfl
  have hInt23 : (1578322228818132263465305328127000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1578322228818132263465305328127000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7293488758119464747887535339965033449084001 : Int) * 1578322228818132263465305328127000025000000 = (7293488758119464747887535339965033449084001 : Int) * 1578322228818132263465305328127000025000000 := rfl
  have hBridge26 : ((q11EdgeS002G012082P00U ^ 2) + (q11EdgeS002G012082Y ^ 2)) = q11EdgeS002G012082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G012082P00AtanArgument_exact : q11EdgeS002G012082P00U / q11EdgeS002G012082Y = q11EdgeS002G012082P00AtanArgument := by
  have hBridge1 : q11EdgeS002G012082P00U = N3.frac (2692973557333479260751) (1256312950191206245000) := rfl
  have hBridge2 : q11EdgeS002G012082Y = N3.frac (40685219735000000) (251262590038241249) := rfl
  have hInt3 : (1256312950191206245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (251262590038241249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (203426098675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (40685219735000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2692973557333479260751 : Int) * 251262590038241249 * (203426098675000000000 : Int) = (2692973557333479260751 : Int) * 1256312950191206245000 * (40685219735000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G012082P00U / q11EdgeS002G012082Y) = N3.frac (2692973557333479260751) (203426098675000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G012082P00AtanArgument = N3.frac (2692973557333479260751) (203426098675000000000) := rfl
  have hInt10 : (203426098675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (203426098675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2692973557333479260751 : Int) * 203426098675000000000 = (2692973557333479260751 : Int) * 203426098675000000000 := rfl
  have hBridge13 : (q11EdgeS002G012082P00U / q11EdgeS002G012082Y) = q11EdgeS002G012082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G012082P00LogK : Int := 2
def q11EdgeS002G012082P00LogDown : Rat := ((1270221560303 : Rat) / 1099511627776)
def q11EdgeS002G012082P00LogUp : Rat := ((79388847519 : Rat) / 68719476736)
def q11EdgeS002G012082P00LogY : Rat := ((170709932527 : Rat) / 2369733188079)
theorem q11EdgeS002G012082P00LogK_exact : logRed q11EdgeS002G012082P00LogArgument = q11EdgeS002G012082P00LogK := by
  have hBridge1 : q11EdgeS002G012082P00LogArgument = N3.frac (7293488758119464747887535339965033449084001) (1578322228818132263465305328127000025000000) := rfl
  have hInt2 : (1578322228818132263465305328127000025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-355575118846484188964398711364138543083999 : Int) * 7293488758119464747887535339965033449084001 + (1643126533113446224789949284529714507657606 : Int) * 1578322228818132263465305328127000025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G012082P00LogArgument.num = (7293488758119464747887535339965033449084001 : Int) ∧ q11EdgeS002G012082P00LogArgument.den = (1578322228818132263465305328127000025000000 : Nat) := N3.canonical hInt2 (-355575118846484188964398711364138543083999) (1643126533113446224789949284529714507657606) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 7293488758119464747887535339965033449084001 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (7293488758119464747887535339965033449084001 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 7293488758119464747887535339965033449084001 = 142 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1578322228818132263465305328127000025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1578322228818132263465305328127000025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1578322228818132263465305328127000025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (1578322228818132263465305328127000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6313288915272529053861221312508000100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7293488758119464747887535339965033449084001 : Int) * 1 * (6313288915272529053861221312508000100000000 : Int) = (7293488758119464747887535339965033449084001 : Int) * 1578322228818132263465305328127000025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G012082P00LogArgument / pow2z (2 : Int)) = N3.frac (7293488758119464747887535339965033449084001) (6313288915272529053861221312508000100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (6313288915272529053861221312508000100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6313288915272529053861221312508000099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (7293488758119464747887535339965033449084001 : Int) * 3 ≤ (4 : Int) * 6313288915272529053861221312508000100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3372689386731721971782279230136900052747997 rfl
  have hBridge42 : (q11EdgeS002G012082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (6313288915272529053861221312508000100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6313288915272529053861221312508000099999999 rfl
  have hInt45 : (2 : Int) * 6313288915272529053861221312508000100000000 ≤ (7293488758119464747887535339965033449084001 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9253888443813336135940163394879100147252003 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G012082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (142 : Int) - 140 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G012082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G012082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 7293488758119464747887535339965033449084001 : Int) - (Nat.log2 1578322228818132263465305328127000025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G012082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G012082P00LogDown_exact : rdn (q11EdgeS002G012082P00LogArgument / pow2z q11EdgeS002G012082P00LogK) = q11EdgeS002G012082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G012082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G012082P00LogK]
  have hBridge8 : pow2z q11EdgeS002G012082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082P00LogArgument = N3.frac (7293488758119464747887535339965033449084001) (1578322228818132263465305328127000025000000) := rfl
  have hInt10 : (1578322228818132263465305328127000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6313288915272529053861221312508000100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7293488758119464747887535339965033449084001 : Int) * 1 * (6313288915272529053861221312508000100000000 : Int) = (7293488758119464747887535339965033449084001 : Int) * 1578322228818132263465305328127000025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G012082P00LogArgument / pow2z q11EdgeS002G012082P00LogK) = N3.frac (7293488758119464747887535339965033449084001) (6313288915272529053861221312508000100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6313288915272529053861221312508000100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1270221560303 : Int) * 6313288915272529053861221312508000100000000 ≤ (7293488758119464747887535339965033449084001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4783200351172576626570017332557525368811776 rfl
  have hInt18 : (7293488758119464747887535339965033449084001 : Int) * 1099511627776 < ((1270221560303 : Int)+1) * 6313288915272529053861221312508000100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1530088564099952427291203979950474731188223 rfl
  have hBridge19 : (rdn (q11EdgeS002G012082P00LogArgument / pow2z q11EdgeS002G012082P00LogK)) = N3.frac (1270221560303) 1099511627776 := root129_rdn_cert (1270221560303 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G012082P00LogDown = N3.frac (1270221560303) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1270221560303 : Int) * 1099511627776 = (1270221560303 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G012082P00LogArgument / pow2z q11EdgeS002G012082P00LogK)) = q11EdgeS002G012082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G012082P00LogUp_exact : rup (q11EdgeS002G012082P00LogArgument / pow2z q11EdgeS002G012082P00LogK) = q11EdgeS002G012082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G012082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G012082P00LogK]
  have hBridge8 : pow2z q11EdgeS002G012082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082P00LogArgument = N3.frac (7293488758119464747887535339965033449084001) (1578322228818132263465305328127000025000000) := rfl
  have hInt10 : (1578322228818132263465305328127000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6313288915272529053861221312508000100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7293488758119464747887535339965033449084001 : Int) * 1 * (6313288915272529053861221312508000100000000 : Int) = (7293488758119464747887535339965033449084001 : Int) * 1578322228818132263465305328127000025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G012082P00LogArgument / pow2z q11EdgeS002G012082P00LogK) = N3.frac (7293488758119464747887535339965033449084001) (6313288915272529053861221312508000100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6313288915272529053861221312508000100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1270221560304 : Int)-1) * 6313288915272529053861221312508000100000000 < (7293488758119464747887535339965033449084001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4783200351172576626570017332557525368811775 rfl
  have hInt18 : (7293488758119464747887535339965033449084001 : Int) * 1099511627776 ≤ (1270221560304 : Int) * 6313288915272529053861221312508000100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1530088564099952427291203979950474731188224 rfl
  have hBridge19 : (rup (q11EdgeS002G012082P00LogArgument / pow2z q11EdgeS002G012082P00LogK)) = N3.frac (1270221560304) 1099511627776 := root129_rup_cert (1270221560304 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G012082P00LogUp = N3.frac (79388847519) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1270221560304 : Int) * 68719476736 = (79388847519 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G012082P00LogArgument / pow2z q11EdgeS002G012082P00LogK)) = q11EdgeS002G012082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G012082P00LogY_exact : logCoordinate q11EdgeS002G012082P00LogDown = q11EdgeS002G012082P00LogY := by
  have hBridge1 : q11EdgeS002G012082P00LogDown = N3.frac (1270221560303) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1270221560303 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (170709932527 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G012082P00LogDown - (1 : Rat)) = N3.frac (170709932527) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1270221560303 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2369733188079 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G012082P00LogDown + (1 : Rat)) = N3.frac (2369733188079) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2369733188079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2369733188079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (170709932527 : Int) * 1099511627776 * (2369733188079 : Int) = (170709932527 : Int) * 1099511627776 * (2369733188079 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G012082P00LogDown - (1 : Rat)) / (q11EdgeS002G012082P00LogDown + (1 : Rat))) = N3.frac (170709932527) (2369733188079) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G012082P00LogDown = ((q11EdgeS002G012082P00LogDown - (1 : Rat)) / (q11EdgeS002G012082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G012082P00LogDown = N3.frac (170709932527) (2369733188079) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G012082P00LogY = N3.frac (170709932527) (2369733188079) := rfl
  have hInt23 : (2369733188079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2369733188079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (170709932527 : Int) * 2369733188079 = (170709932527 : Int) * 2369733188079 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G012082P00LogDown = q11EdgeS002G012082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G012082P00LogH0 : Rat := ((717937971362309783489087959013616299235807844500747819474982193678809836712250497406627503572030301420090076085942833624867204 : Rat) / 716694354602919356908599647221267502201426779053806144605755552037958336313933798241806377538693003480305659029067085792790795)
def q11EdgeS002G012082P00LogH1 : Rat := ((42674553392281599508343397647048136933655443617215249042249267153748880066815784796207943665671800921 : Rat) / 127624802139574489912610460393709861693128791457494039396686515048506911313364411323496671525600461995)
def q11EdgeS002G012082P00LogH2 : Rat := ((4562254536726013122167370539784634617789677181947033899021310217871603218464 : Rat) / 22726689580511438257588846885011664342131839517399479461328399263189999365195)
def q11EdgeS002G012082P00LogH3 : Rat := ((116098343733803808366895513989063954076168376282365 : Rat) / 809407592615209564181839439776489726657105457804079)
def q11EdgeS002G012082P00LogH4 : Rat := ((2297565412558667744380156 : Rat) / 20590663069837891021604217)
def q11EdgeS002G012082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G012082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G012082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G012082P00LogP1 : Rat := ((29141881063372892605729 : Rat) / 5615635382683061187710241)
def q11EdgeS002G012082P00LogP2 : Rat := ((849249231911771593899992389715261363443621441 : Rat) / 31535360751241931072019718432850249090536576278081)
def q11EdgeS002G012082P00LogP3 : Rat := ((24748720109533630658056446867565342853067425609791441086718743835489 : Rat) / 177091087640348869539653352350740241627001346888827112685675838414467527521)
def q11EdgeS002G012082P00LogP4 : Rat := ((721224257902734011765753095186008683264121682310796003900694099029653420288168148914916481 : Rat) / 994478977710970051267094496574362558647756816551901605688466351027326581662579828494779258641042561)
def q11EdgeS002G012082P00LogP5 : Rat := ((21017831543820851586246734122815308325396230424906266713783111344990793954887848816154400810997485013516497119649 : Rat) / 5584631334568202781105971277048837679491637239380307620304588717178896127121562064221867876924880546599784356070652616567201)
def q11EdgeS002G012082P00LogP6 : Rat := ((612499147060034323476925740576026677600543508822027925285960700249291720492067636733651572699134673043626229475549031703161438695869121 : Rat) / 31361253321641724142043478262685178239672384922679186038251006009232907050422389217972490988893085219033731302289104925924881389282806565370892405441)
theorem q11EdgeS002G012082P00LogH6_exact : hsum (q11EdgeS002G012082P00LogY ^ 2) 6 0 = q11EdgeS002G012082P00LogH6 := by
  have hBridge1 : q11EdgeS002G012082P00LogY = N3.frac (170709932527) (2369733188079) := rfl
  have hInt2 : (2369733188079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2369733188079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5615635382683061187710241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (170709932527 : Int) * (170709932527 : Int) * (5615635382683061187710241 : Int) = (29141881063372892605729 : Int) * 2369733188079 * 2369733188079 := rfl
  have hBridge6 : (q11EdgeS002G012082P00LogY * q11EdgeS002G012082P00LogY) = N3.frac (29141881063372892605729) (5615635382683061187710241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P00LogY ^ 2) = (q11EdgeS002G012082P00LogY * q11EdgeS002G012082P00LogY) := pow_two q11EdgeS002G012082P00LogY
  have hBridge8 : (q11EdgeS002G012082P00LogY ^ 2) = N3.frac (29141881063372892605729) (5615635382683061187710241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G012082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G012082P00LogH5_exact : hsum (q11EdgeS002G012082P00LogY ^ 2) 5 1 = q11EdgeS002G012082P00LogH5 := by
  have hBridge1 : q11EdgeS002G012082P00LogY = N3.frac (170709932527) (2369733188079) := rfl
  have hInt2 : (2369733188079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2369733188079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5615635382683061187710241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (170709932527 : Int) * (170709932527 : Int) * (5615635382683061187710241 : Int) = (29141881063372892605729 : Int) * 2369733188079 * 2369733188079 := rfl
  have hBridge6 : (q11EdgeS002G012082P00LogY * q11EdgeS002G012082P00LogY) = N3.frac (29141881063372892605729) (5615635382683061187710241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P00LogY ^ 2) = (q11EdgeS002G012082P00LogY * q11EdgeS002G012082P00LogY) := pow_two q11EdgeS002G012082P00LogY
  have hBridge8 : (q11EdgeS002G012082P00LogY ^ 2) = N3.frac (29141881063372892605729) (5615635382683061187710241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G012082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5615635382683061187710241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29141881063372892605729 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5615635382683061187710241 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G012082P00LogY ^ 2) * q11EdgeS002G012082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G012082P00LogY ^ 2) * q11EdgeS002G012082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G012082P00LogY ^ 2) * q11EdgeS002G012082P00LogH6)) = q11EdgeS002G012082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G012082P00LogY ^ 2) 5 0 q11EdgeS002G012082P00LogH6 q11EdgeS002G012082P00LogH5 q11EdgeS002G012082P00LogH6_exact hBridge32
theorem q11EdgeS002G012082P00LogH4_exact : hsum (q11EdgeS002G012082P00LogY ^ 2) 4 2 = q11EdgeS002G012082P00LogH4 := by
  have hBridge1 : q11EdgeS002G012082P00LogY = N3.frac (170709932527) (2369733188079) := rfl
  have hInt2 : (2369733188079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2369733188079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5615635382683061187710241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (170709932527 : Int) * (170709932527 : Int) * (5615635382683061187710241 : Int) = (29141881063372892605729 : Int) * 2369733188079 * 2369733188079 := rfl
  have hBridge6 : (q11EdgeS002G012082P00LogY * q11EdgeS002G012082P00LogY) = N3.frac (29141881063372892605729) (5615635382683061187710241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P00LogY ^ 2) = (q11EdgeS002G012082P00LogY * q11EdgeS002G012082P00LogY) := pow_two q11EdgeS002G012082P00LogY
  have hBridge8 : (q11EdgeS002G012082P00LogY ^ 2) = N3.frac (29141881063372892605729) (5615635382683061187710241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082P00LogH4 = N3.frac (2297565412558667744380156) (20590663069837891021604217) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G012082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5615635382683061187710241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (61771989209513673064812651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29141881063372892605729 : Int) * (1 : Int) * (61771989209513673064812651 : Int) = (29141881063372892605729 : Int) * 5615635382683061187710241 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G012082P00LogY ^ 2) * q11EdgeS002G012082P00LogH5) = N3.frac (29141881063372892605729) (61771989209513673064812651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (61771989209513673064812651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (20590663069837891021604217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 61771989209513673064812651 + (29141881063372892605729 : Int) * 9) * (20590663069837891021604217 : Int) = (2297565412558667744380156 : Int) * 9 * 61771989209513673064812651 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G012082P00LogY ^ 2) * q11EdgeS002G012082P00LogH5)) = N3.frac (2297565412558667744380156) (20590663069837891021604217) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20590663069837891021604217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20590663069837891021604217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2297565412558667744380156 : Int) * 20590663069837891021604217 = (2297565412558667744380156 : Int) * 20590663069837891021604217 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G012082P00LogY ^ 2) * q11EdgeS002G012082P00LogH5)) = q11EdgeS002G012082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G012082P00LogY ^ 2) 4 1 q11EdgeS002G012082P00LogH5 q11EdgeS002G012082P00LogH4 q11EdgeS002G012082P00LogH5_exact hBridge32
theorem q11EdgeS002G012082P00LogH3_exact : hsum (q11EdgeS002G012082P00LogY ^ 2) 3 3 = q11EdgeS002G012082P00LogH3 := by
  have hBridge1 : q11EdgeS002G012082P00LogY = N3.frac (170709932527) (2369733188079) := rfl
  have hInt2 : (2369733188079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2369733188079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5615635382683061187710241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (170709932527 : Int) * (170709932527 : Int) * (5615635382683061187710241 : Int) = (29141881063372892605729 : Int) * 2369733188079 * 2369733188079 := rfl
  have hBridge6 : (q11EdgeS002G012082P00LogY * q11EdgeS002G012082P00LogY) = N3.frac (29141881063372892605729) (5615635382683061187710241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P00LogY ^ 2) = (q11EdgeS002G012082P00LogY * q11EdgeS002G012082P00LogY) := pow_two q11EdgeS002G012082P00LogY
  have hBridge8 : (q11EdgeS002G012082P00LogY ^ 2) = N3.frac (29141881063372892605729) (5615635382683061187710241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082P00LogH3 = N3.frac (116098343733803808366895513989063954076168376282365) (809407592615209564181839439776489726657105457804079) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G012082P00LogH4 = N3.frac (2297565412558667744380156) (20590663069837891021604217) := rfl
  have hInt19 : (5615635382683061187710241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20590663069837891021604217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (115629656087887080597405634253784246665300779686297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29141881063372892605729 : Int) * (2297565412558667744380156 : Int) * (115629656087887080597405634253784246665300779686297 : Int) = (66955377988103967069982819325672487266799513724 : Int) * 5615635382683061187710241 * 20590663069837891021604217 := rfl
  have hBridge23 : ((q11EdgeS002G012082P00LogY ^ 2) * q11EdgeS002G012082P00LogH4) = N3.frac (66955377988103967069982819325672487266799513724) (115629656087887080597405634253784246665300779686297) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (115629656087887080597405634253784246665300779686297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (809407592615209564181839439776489726657105457804079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 115629656087887080597405634253784246665300779686297 + (66955377988103967069982819325672487266799513724 : Int) * 7) * (809407592615209564181839439776489726657105457804079 : Int) = (116098343733803808366895513989063954076168376282365 : Int) * 7 * 115629656087887080597405634253784246665300779686297 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G012082P00LogY ^ 2) * q11EdgeS002G012082P00LogH4)) = N3.frac (116098343733803808366895513989063954076168376282365) (809407592615209564181839439776489726657105457804079) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (809407592615209564181839439776489726657105457804079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (809407592615209564181839439776489726657105457804079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (116098343733803808366895513989063954076168376282365 : Int) * 809407592615209564181839439776489726657105457804079 = (116098343733803808366895513989063954076168376282365 : Int) * 809407592615209564181839439776489726657105457804079 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G012082P00LogY ^ 2) * q11EdgeS002G012082P00LogH4)) = q11EdgeS002G012082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G012082P00LogY ^ 2) 3 2 q11EdgeS002G012082P00LogH4 q11EdgeS002G012082P00LogH3 q11EdgeS002G012082P00LogH4_exact hBridge32
theorem q11EdgeS002G012082P00LogH2_exact : hsum (q11EdgeS002G012082P00LogY ^ 2) 2 4 = q11EdgeS002G012082P00LogH2 := by
  have hBridge1 : q11EdgeS002G012082P00LogY = N3.frac (170709932527) (2369733188079) := rfl
  have hInt2 : (2369733188079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2369733188079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5615635382683061187710241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (170709932527 : Int) * (170709932527 : Int) * (5615635382683061187710241 : Int) = (29141881063372892605729 : Int) * 2369733188079 * 2369733188079 := rfl
  have hBridge6 : (q11EdgeS002G012082P00LogY * q11EdgeS002G012082P00LogY) = N3.frac (29141881063372892605729) (5615635382683061187710241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P00LogY ^ 2) = (q11EdgeS002G012082P00LogY * q11EdgeS002G012082P00LogY) := pow_two q11EdgeS002G012082P00LogY
  have hBridge8 : (q11EdgeS002G012082P00LogY ^ 2) = N3.frac (29141881063372892605729) (5615635382683061187710241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082P00LogH2 = N3.frac (4562254536726013122167370539784634617789677181947033899021310217871603218464) (22726689580511438257588846885011664342131839517399479461328399263189999365195) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G012082P00LogH3 = N3.frac (116098343733803808366895513989063954076168376282365) (809407592615209564181839439776489726657105457804079) := rfl
  have hInt19 : (5615635382683061187710241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (809407592615209564181839439776489726657105457804079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4545337916102287651517769377002332868426367903479895892265679852637999873039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29141881063372892605729 : Int) * (116098343733803808366895513989063954076168376282365 : Int) * (4545337916102287651517769377002332868426367903479895892265679852637999873039 : Int) = (3383324124745094129920232556460349872661855693427601351126073046720669085 : Int) * 5615635382683061187710241 * 809407592615209564181839439776489726657105457804079 := rfl
  have hBridge23 : ((q11EdgeS002G012082P00LogY ^ 2) * q11EdgeS002G012082P00LogH3) = N3.frac (3383324124745094129920232556460349872661855693427601351126073046720669085) (4545337916102287651517769377002332868426367903479895892265679852637999873039) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4545337916102287651517769377002332868426367903479895892265679852637999873039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22726689580511438257588846885011664342131839517399479461328399263189999365195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4545337916102287651517769377002332868426367903479895892265679852637999873039 + (3383324124745094129920232556460349872661855693427601351126073046720669085 : Int) * 5) * (22726689580511438257588846885011664342131839517399479461328399263189999365195 : Int) = (4562254536726013122167370539784634617789677181947033899021310217871603218464 : Int) * 5 * 4545337916102287651517769377002332868426367903479895892265679852637999873039 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G012082P00LogY ^ 2) * q11EdgeS002G012082P00LogH3)) = N3.frac (4562254536726013122167370539784634617789677181947033899021310217871603218464) (22726689580511438257588846885011664342131839517399479461328399263189999365195) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22726689580511438257588846885011664342131839517399479461328399263189999365195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22726689580511438257588846885011664342131839517399479461328399263189999365195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4562254536726013122167370539784634617789677181947033899021310217871603218464 : Int) * 22726689580511438257588846885011664342131839517399479461328399263189999365195 = (4562254536726013122167370539784634617789677181947033899021310217871603218464 : Int) * 22726689580511438257588846885011664342131839517399479461328399263189999365195 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G012082P00LogY ^ 2) * q11EdgeS002G012082P00LogH3)) = q11EdgeS002G012082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G012082P00LogY ^ 2) 2 3 q11EdgeS002G012082P00LogH3 q11EdgeS002G012082P00LogH2 q11EdgeS002G012082P00LogH3_exact hBridge32
theorem q11EdgeS002G012082P00LogH1_exact : hsum (q11EdgeS002G012082P00LogY ^ 2) 1 5 = q11EdgeS002G012082P00LogH1 := by
  have hBridge1 : q11EdgeS002G012082P00LogY = N3.frac (170709932527) (2369733188079) := rfl
  have hInt2 : (2369733188079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2369733188079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5615635382683061187710241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (170709932527 : Int) * (170709932527 : Int) * (5615635382683061187710241 : Int) = (29141881063372892605729 : Int) * 2369733188079 * 2369733188079 := rfl
  have hBridge6 : (q11EdgeS002G012082P00LogY * q11EdgeS002G012082P00LogY) = N3.frac (29141881063372892605729) (5615635382683061187710241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P00LogY ^ 2) = (q11EdgeS002G012082P00LogY * q11EdgeS002G012082P00LogY) := pow_two q11EdgeS002G012082P00LogY
  have hBridge8 : (q11EdgeS002G012082P00LogY ^ 2) = N3.frac (29141881063372892605729) (5615635382683061187710241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082P00LogH1 = N3.frac (42674553392281599508343397647048136933655443617215249042249267153748880066815784796207943665671800921) (127624802139574489912610460393709861693128791457494039396686515048506911313364411323496671525600461995) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G012082P00LogH2 = N3.frac (4562254536726013122167370539784634617789677181947033899021310217871603218464) (22726689580511438257588846885011664342131839517399479461328399263189999365195) := rfl
  have hInt19 : (5615635382683061187710241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22726689580511438257588846885011664342131839517399479461328399263189999365195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (127624802139574489912610460393709861693128791457494039396686515048506911313364411323496671525600461995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29141881063372892605729 : Int) * (4562254536726013122167370539784634617789677181947033899021310217871603218464 : Int) * (127624802139574489912610460393709861693128791457494039396686515048506911313364411323496671525600461995 : Int) = (132952679090102870806577515811516369279179798050569243353762137579909629027647688375719823804980256 : Int) * 5615635382683061187710241 * 22726689580511438257588846885011664342131839517399479461328399263189999365195 := rfl
  have hBridge23 : ((q11EdgeS002G012082P00LogY ^ 2) * q11EdgeS002G012082P00LogH2) = N3.frac (132952679090102870806577515811516369279179798050569243353762137579909629027647688375719823804980256) (127624802139574489912610460393709861693128791457494039396686515048506911313364411323496671525600461995) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (127624802139574489912610460393709861693128791457494039396686515048506911313364411323496671525600461995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (127624802139574489912610460393709861693128791457494039396686515048506911313364411323496671525600461995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 127624802139574489912610460393709861693128791457494039396686515048506911313364411323496671525600461995 + (132952679090102870806577515811516369279179798050569243353762137579909629027647688375719823804980256 : Int) * 3) * (127624802139574489912610460393709861693128791457494039396686515048506911313364411323496671525600461995 : Int) = (42674553392281599508343397647048136933655443617215249042249267153748880066815784796207943665671800921 : Int) * 3 * 127624802139574489912610460393709861693128791457494039396686515048506911313364411323496671525600461995 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G012082P00LogY ^ 2) * q11EdgeS002G012082P00LogH2)) = N3.frac (42674553392281599508343397647048136933655443617215249042249267153748880066815784796207943665671800921) (127624802139574489912610460393709861693128791457494039396686515048506911313364411323496671525600461995) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (127624802139574489912610460393709861693128791457494039396686515048506911313364411323496671525600461995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (127624802139574489912610460393709861693128791457494039396686515048506911313364411323496671525600461995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (42674553392281599508343397647048136933655443617215249042249267153748880066815784796207943665671800921 : Int) * 127624802139574489912610460393709861693128791457494039396686515048506911313364411323496671525600461995 = (42674553392281599508343397647048136933655443617215249042249267153748880066815784796207943665671800921 : Int) * 127624802139574489912610460393709861693128791457494039396686515048506911313364411323496671525600461995 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G012082P00LogY ^ 2) * q11EdgeS002G012082P00LogH2)) = q11EdgeS002G012082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G012082P00LogY ^ 2) 1 4 q11EdgeS002G012082P00LogH2 q11EdgeS002G012082P00LogH1 q11EdgeS002G012082P00LogH2_exact hBridge32
theorem q11EdgeS002G012082P00LogH0_exact : hsum (q11EdgeS002G012082P00LogY ^ 2) 0 6 = q11EdgeS002G012082P00LogH0 := by
  have hBridge1 : q11EdgeS002G012082P00LogY = N3.frac (170709932527) (2369733188079) := rfl
  have hInt2 : (2369733188079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2369733188079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5615635382683061187710241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (170709932527 : Int) * (170709932527 : Int) * (5615635382683061187710241 : Int) = (29141881063372892605729 : Int) * 2369733188079 * 2369733188079 := rfl
  have hBridge6 : (q11EdgeS002G012082P00LogY * q11EdgeS002G012082P00LogY) = N3.frac (29141881063372892605729) (5615635382683061187710241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P00LogY ^ 2) = (q11EdgeS002G012082P00LogY * q11EdgeS002G012082P00LogY) := pow_two q11EdgeS002G012082P00LogY
  have hBridge8 : (q11EdgeS002G012082P00LogY ^ 2) = N3.frac (29141881063372892605729) (5615635382683061187710241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082P00LogH0 = N3.frac (717937971362309783489087959013616299235807844500747819474982193678809836712250497406627503572030301420090076085942833624867204) (716694354602919356908599647221267502201426779053806144605755552037958336313933798241806377538693003480305659029067085792790795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G012082P00LogH1 = N3.frac (42674553392281599508343397647048136933655443617215249042249267153748880066815784796207943665671800921) (127624802139574489912610460393709861693128791457494039396686515048506911313364411323496671525600461995) := rfl
  have hInt19 : (5615635382683061187710241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (127624802139574489912610460393709861693128791457494039396686515048506911313364411323496671525600461995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (716694354602919356908599647221267502201426779053806144605755552037958336313933798241806377538693003480305659029067085792790795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29141881063372892605729 : Int) * (42674553392281599508343397647048136933655443617215249042249267153748880066815784796207943665671800921 : Int) * (716694354602919356908599647221267502201426779053806144605755552037958336313933798241806377538693003480305659029067085792790795 : Int) = (1243616759390426580488311792348797034381065446941674869226641640851500398316699164821126033337297939784417056875747832076409 : Int) * 5615635382683061187710241 * 127624802139574489912610460393709861693128791457494039396686515048506911313364411323496671525600461995 := rfl
  have hBridge23 : ((q11EdgeS002G012082P00LogY ^ 2) * q11EdgeS002G012082P00LogH1) = N3.frac (1243616759390426580488311792348797034381065446941674869226641640851500398316699164821126033337297939784417056875747832076409) (716694354602919356908599647221267502201426779053806144605755552037958336313933798241806377538693003480305659029067085792790795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (716694354602919356908599647221267502201426779053806144605755552037958336313933798241806377538693003480305659029067085792790795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (716694354602919356908599647221267502201426779053806144605755552037958336313933798241806377538693003480305659029067085792790795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 716694354602919356908599647221267502201426779053806144605755552037958336313933798241806377538693003480305659029067085792790795 + (1243616759390426580488311792348797034381065446941674869226641640851500398316699164821126033337297939784417056875747832076409 : Int) * 1) * (716694354602919356908599647221267502201426779053806144605755552037958336313933798241806377538693003480305659029067085792790795 : Int) = (717937971362309783489087959013616299235807844500747819474982193678809836712250497406627503572030301420090076085942833624867204 : Int) * 1 * 716694354602919356908599647221267502201426779053806144605755552037958336313933798241806377538693003480305659029067085792790795 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G012082P00LogY ^ 2) * q11EdgeS002G012082P00LogH1)) = N3.frac (717937971362309783489087959013616299235807844500747819474982193678809836712250497406627503572030301420090076085942833624867204) (716694354602919356908599647221267502201426779053806144605755552037958336313933798241806377538693003480305659029067085792790795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (716694354602919356908599647221267502201426779053806144605755552037958336313933798241806377538693003480305659029067085792790795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (716694354602919356908599647221267502201426779053806144605755552037958336313933798241806377538693003480305659029067085792790795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (717937971362309783489087959013616299235807844500747819474982193678809836712250497406627503572030301420090076085942833624867204 : Int) * 716694354602919356908599647221267502201426779053806144605755552037958336313933798241806377538693003480305659029067085792790795 = (717937971362309783489087959013616299235807844500747819474982193678809836712250497406627503572030301420090076085942833624867204 : Int) * 716694354602919356908599647221267502201426779053806144605755552037958336313933798241806377538693003480305659029067085792790795 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G012082P00LogY ^ 2) * q11EdgeS002G012082P00LogH1)) = q11EdgeS002G012082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G012082P00LogY ^ 2) 0 5 q11EdgeS002G012082P00LogH1 q11EdgeS002G012082P00LogH0 q11EdgeS002G012082P00LogH1_exact hBridge32
theorem q11EdgeS002G012082P00LogP0_exact : (q11EdgeS002G012082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G012082P00LogP0 := by
  have hBridge1 : q11EdgeS002G012082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G012082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G012082P00LogP1_exact : (q11EdgeS002G012082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G012082P00LogP1 := by
  have hBridge1 : q11EdgeS002G012082P00LogP1 = N3.frac (29141881063372892605729) (5615635382683061187710241) := rfl
  have hBridge2 : q11EdgeS002G012082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G012082P00LogY = N3.frac (170709932527) (2369733188079) := rfl
  have hInt4 : (2369733188079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2369733188079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5615635382683061187710241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (170709932527 : Int) * (170709932527 : Int) * (5615635382683061187710241 : Int) = (29141881063372892605729 : Int) * 2369733188079 * 2369733188079 := rfl
  have hBridge8 : (q11EdgeS002G012082P00LogY * q11EdgeS002G012082P00LogY) = N3.frac (29141881063372892605729) (5615635382683061187710241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082P00LogY ^ 2) = (q11EdgeS002G012082P00LogY * q11EdgeS002G012082P00LogY) := pow_two q11EdgeS002G012082P00LogY
  have hBridge10 : (q11EdgeS002G012082P00LogY ^ 2) = N3.frac (29141881063372892605729) (5615635382683061187710241) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5615635382683061187710241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5615635382683061187710241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (29141881063372892605729 : Int) * (5615635382683061187710241 : Int) = (29141881063372892605729 : Int) * 1 * 5615635382683061187710241 := rfl
  have hBridge15 : (q11EdgeS002G012082P00LogP0 * (q11EdgeS002G012082P00LogY ^ 2)) = N3.frac (29141881063372892605729) (5615635382683061187710241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5615635382683061187710241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5615635382683061187710241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29141881063372892605729 : Int) * 5615635382683061187710241 = (29141881063372892605729 : Int) * 5615635382683061187710241 := rfl
  have hBridge19 : (q11EdgeS002G012082P00LogP0 * (q11EdgeS002G012082P00LogY ^ 2)) = q11EdgeS002G012082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082P00LogY ^ 2) 0 q11EdgeS002G012082P00LogP0 q11EdgeS002G012082P00LogP1 q11EdgeS002G012082P00LogP0_exact hBridge19
theorem q11EdgeS002G012082P00LogP2_exact : (q11EdgeS002G012082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G012082P00LogP2 := by
  have hBridge1 : q11EdgeS002G012082P00LogP2 = N3.frac (849249231911771593899992389715261363443621441) (31535360751241931072019718432850249090536576278081) := rfl
  have hBridge2 : q11EdgeS002G012082P00LogP1 = N3.frac (29141881063372892605729) (5615635382683061187710241) := rfl
  have hBridge3 : q11EdgeS002G012082P00LogY = N3.frac (170709932527) (2369733188079) := rfl
  have hInt4 : (2369733188079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2369733188079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5615635382683061187710241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (170709932527 : Int) * (170709932527 : Int) * (5615635382683061187710241 : Int) = (29141881063372892605729 : Int) * 2369733188079 * 2369733188079 := rfl
  have hBridge8 : (q11EdgeS002G012082P00LogY * q11EdgeS002G012082P00LogY) = N3.frac (29141881063372892605729) (5615635382683061187710241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082P00LogY ^ 2) = (q11EdgeS002G012082P00LogY * q11EdgeS002G012082P00LogY) := pow_two q11EdgeS002G012082P00LogY
  have hBridge10 : (q11EdgeS002G012082P00LogY ^ 2) = N3.frac (29141881063372892605729) (5615635382683061187710241) := hBridge9.trans hBridge8
  have hInt11 : (5615635382683061187710241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5615635382683061187710241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (31535360751241931072019718432850249090536576278081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29141881063372892605729 : Int) * (29141881063372892605729 : Int) * (31535360751241931072019718432850249090536576278081 : Int) = (849249231911771593899992389715261363443621441 : Int) * 5615635382683061187710241 * 5615635382683061187710241 := rfl
  have hBridge15 : (q11EdgeS002G012082P00LogP1 * (q11EdgeS002G012082P00LogY ^ 2)) = N3.frac (849249231911771593899992389715261363443621441) (31535360751241931072019718432850249090536576278081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31535360751241931072019718432850249090536576278081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (31535360751241931072019718432850249090536576278081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (849249231911771593899992389715261363443621441 : Int) * 31535360751241931072019718432850249090536576278081 = (849249231911771593899992389715261363443621441 : Int) * 31535360751241931072019718432850249090536576278081 := rfl
  have hBridge19 : (q11EdgeS002G012082P00LogP1 * (q11EdgeS002G012082P00LogY ^ 2)) = q11EdgeS002G012082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082P00LogY ^ 2) 1 q11EdgeS002G012082P00LogP1 q11EdgeS002G012082P00LogP2 q11EdgeS002G012082P00LogP1_exact hBridge19
theorem q11EdgeS002G012082P00LogP3_exact : (q11EdgeS002G012082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G012082P00LogP3 := by
  have hBridge1 : q11EdgeS002G012082P00LogP3 = N3.frac (24748720109533630658056446867565342853067425609791441086718743835489) (177091087640348869539653352350740241627001346888827112685675838414467527521) := rfl
  have hBridge2 : q11EdgeS002G012082P00LogP2 = N3.frac (849249231911771593899992389715261363443621441) (31535360751241931072019718432850249090536576278081) := rfl
  have hBridge3 : q11EdgeS002G012082P00LogY = N3.frac (170709932527) (2369733188079) := rfl
  have hInt4 : (2369733188079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2369733188079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5615635382683061187710241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (170709932527 : Int) * (170709932527 : Int) * (5615635382683061187710241 : Int) = (29141881063372892605729 : Int) * 2369733188079 * 2369733188079 := rfl
  have hBridge8 : (q11EdgeS002G012082P00LogY * q11EdgeS002G012082P00LogY) = N3.frac (29141881063372892605729) (5615635382683061187710241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082P00LogY ^ 2) = (q11EdgeS002G012082P00LogY * q11EdgeS002G012082P00LogY) := pow_two q11EdgeS002G012082P00LogY
  have hBridge10 : (q11EdgeS002G012082P00LogY ^ 2) = N3.frac (29141881063372892605729) (5615635382683061187710241) := hBridge9.trans hBridge8
  have hInt11 : (31535360751241931072019718432850249090536576278081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5615635382683061187710241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (177091087640348869539653352350740241627001346888827112685675838414467527521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (849249231911771593899992389715261363443621441 : Int) * (29141881063372892605729 : Int) * (177091087640348869539653352350740241627001346888827112685675838414467527521 : Int) = (24748720109533630658056446867565342853067425609791441086718743835489 : Int) * 31535360751241931072019718432850249090536576278081 * 5615635382683061187710241 := rfl
  have hBridge15 : (q11EdgeS002G012082P00LogP2 * (q11EdgeS002G012082P00LogY ^ 2)) = N3.frac (24748720109533630658056446867565342853067425609791441086718743835489) (177091087640348869539653352350740241627001346888827112685675838414467527521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (177091087640348869539653352350740241627001346888827112685675838414467527521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (177091087640348869539653352350740241627001346888827112685675838414467527521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24748720109533630658056446867565342853067425609791441086718743835489 : Int) * 177091087640348869539653352350740241627001346888827112685675838414467527521 = (24748720109533630658056446867565342853067425609791441086718743835489 : Int) * 177091087640348869539653352350740241627001346888827112685675838414467527521 := rfl
  have hBridge19 : (q11EdgeS002G012082P00LogP2 * (q11EdgeS002G012082P00LogY ^ 2)) = q11EdgeS002G012082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082P00LogY ^ 2) 2 q11EdgeS002G012082P00LogP2 q11EdgeS002G012082P00LogP3 q11EdgeS002G012082P00LogP2_exact hBridge19
theorem q11EdgeS002G012082P00LogP4_exact : (q11EdgeS002G012082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G012082P00LogP4 := by
  have hBridge1 : q11EdgeS002G012082P00LogP4 = N3.frac (721224257902734011765753095186008683264121682310796003900694099029653420288168148914916481) (994478977710970051267094496574362558647756816551901605688466351027326581662579828494779258641042561) := rfl
  have hBridge2 : q11EdgeS002G012082P00LogP3 = N3.frac (24748720109533630658056446867565342853067425609791441086718743835489) (177091087640348869539653352350740241627001346888827112685675838414467527521) := rfl
  have hBridge3 : q11EdgeS002G012082P00LogY = N3.frac (170709932527) (2369733188079) := rfl
  have hInt4 : (2369733188079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2369733188079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5615635382683061187710241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (170709932527 : Int) * (170709932527 : Int) * (5615635382683061187710241 : Int) = (29141881063372892605729 : Int) * 2369733188079 * 2369733188079 := rfl
  have hBridge8 : (q11EdgeS002G012082P00LogY * q11EdgeS002G012082P00LogY) = N3.frac (29141881063372892605729) (5615635382683061187710241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082P00LogY ^ 2) = (q11EdgeS002G012082P00LogY * q11EdgeS002G012082P00LogY) := pow_two q11EdgeS002G012082P00LogY
  have hBridge10 : (q11EdgeS002G012082P00LogY ^ 2) = N3.frac (29141881063372892605729) (5615635382683061187710241) := hBridge9.trans hBridge8
  have hInt11 : (177091087640348869539653352350740241627001346888827112685675838414467527521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5615635382683061187710241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (994478977710970051267094496574362558647756816551901605688466351027326581662579828494779258641042561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24748720109533630658056446867565342853067425609791441086718743835489 : Int) * (29141881063372892605729 : Int) * (994478977710970051267094496574362558647756816551901605688466351027326581662579828494779258641042561 : Int) = (721224257902734011765753095186008683264121682310796003900694099029653420288168148914916481 : Int) * 177091087640348869539653352350740241627001346888827112685675838414467527521 * 5615635382683061187710241 := rfl
  have hBridge15 : (q11EdgeS002G012082P00LogP3 * (q11EdgeS002G012082P00LogY ^ 2)) = N3.frac (721224257902734011765753095186008683264121682310796003900694099029653420288168148914916481) (994478977710970051267094496574362558647756816551901605688466351027326581662579828494779258641042561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (994478977710970051267094496574362558647756816551901605688466351027326581662579828494779258641042561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (994478977710970051267094496574362558647756816551901605688466351027326581662579828494779258641042561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (721224257902734011765753095186008683264121682310796003900694099029653420288168148914916481 : Int) * 994478977710970051267094496574362558647756816551901605688466351027326581662579828494779258641042561 = (721224257902734011765753095186008683264121682310796003900694099029653420288168148914916481 : Int) * 994478977710970051267094496574362558647756816551901605688466351027326581662579828494779258641042561 := rfl
  have hBridge19 : (q11EdgeS002G012082P00LogP3 * (q11EdgeS002G012082P00LogY ^ 2)) = q11EdgeS002G012082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082P00LogY ^ 2) 3 q11EdgeS002G012082P00LogP3 q11EdgeS002G012082P00LogP4 q11EdgeS002G012082P00LogP3_exact hBridge19
theorem q11EdgeS002G012082P00LogP5_exact : (q11EdgeS002G012082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G012082P00LogP5 := by
  have hBridge1 : q11EdgeS002G012082P00LogP5 = N3.frac (21017831543820851586246734122815308325396230424906266713783111344990793954887848816154400810997485013516497119649) (5584631334568202781105971277048837679491637239380307620304588717178896127121562064221867876924880546599784356070652616567201) := rfl
  have hBridge2 : q11EdgeS002G012082P00LogP4 = N3.frac (721224257902734011765753095186008683264121682310796003900694099029653420288168148914916481) (994478977710970051267094496574362558647756816551901605688466351027326581662579828494779258641042561) := rfl
  have hBridge3 : q11EdgeS002G012082P00LogY = N3.frac (170709932527) (2369733188079) := rfl
  have hInt4 : (2369733188079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2369733188079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5615635382683061187710241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (170709932527 : Int) * (170709932527 : Int) * (5615635382683061187710241 : Int) = (29141881063372892605729 : Int) * 2369733188079 * 2369733188079 := rfl
  have hBridge8 : (q11EdgeS002G012082P00LogY * q11EdgeS002G012082P00LogY) = N3.frac (29141881063372892605729) (5615635382683061187710241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082P00LogY ^ 2) = (q11EdgeS002G012082P00LogY * q11EdgeS002G012082P00LogY) := pow_two q11EdgeS002G012082P00LogY
  have hBridge10 : (q11EdgeS002G012082P00LogY ^ 2) = N3.frac (29141881063372892605729) (5615635382683061187710241) := hBridge9.trans hBridge8
  have hInt11 : (994478977710970051267094496574362558647756816551901605688466351027326581662579828494779258641042561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5615635382683061187710241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5584631334568202781105971277048837679491637239380307620304588717178896127121562064221867876924880546599784356070652616567201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (721224257902734011765753095186008683264121682310796003900694099029653420288168148914916481 : Int) * (29141881063372892605729 : Int) * (5584631334568202781105971277048837679491637239380307620304588717178896127121562064221867876924880546599784356070652616567201 : Int) = (21017831543820851586246734122815308325396230424906266713783111344990793954887848816154400810997485013516497119649 : Int) * 994478977710970051267094496574362558647756816551901605688466351027326581662579828494779258641042561 * 5615635382683061187710241 := rfl
  have hBridge15 : (q11EdgeS002G012082P00LogP4 * (q11EdgeS002G012082P00LogY ^ 2)) = N3.frac (21017831543820851586246734122815308325396230424906266713783111344990793954887848816154400810997485013516497119649) (5584631334568202781105971277048837679491637239380307620304588717178896127121562064221867876924880546599784356070652616567201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5584631334568202781105971277048837679491637239380307620304588717178896127121562064221867876924880546599784356070652616567201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5584631334568202781105971277048837679491637239380307620304588717178896127121562064221867876924880546599784356070652616567201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (21017831543820851586246734122815308325396230424906266713783111344990793954887848816154400810997485013516497119649 : Int) * 5584631334568202781105971277048837679491637239380307620304588717178896127121562064221867876924880546599784356070652616567201 = (21017831543820851586246734122815308325396230424906266713783111344990793954887848816154400810997485013516497119649 : Int) * 5584631334568202781105971277048837679491637239380307620304588717178896127121562064221867876924880546599784356070652616567201 := rfl
  have hBridge19 : (q11EdgeS002G012082P00LogP4 * (q11EdgeS002G012082P00LogY ^ 2)) = q11EdgeS002G012082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082P00LogY ^ 2) 4 q11EdgeS002G012082P00LogP4 q11EdgeS002G012082P00LogP5 q11EdgeS002G012082P00LogP4_exact hBridge19
theorem q11EdgeS002G012082P00LogP6_exact : (q11EdgeS002G012082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G012082P00LogP6 := by
  have hBridge1 : q11EdgeS002G012082P00LogP6 = N3.frac (612499147060034323476925740576026677600543508822027925285960700249291720492067636733651572699134673043626229475549031703161438695869121) (31361253321641724142043478262685178239672384922679186038251006009232907050422389217972490988893085219033731302289104925924881389282806565370892405441) := rfl
  have hBridge2 : q11EdgeS002G012082P00LogP5 = N3.frac (21017831543820851586246734122815308325396230424906266713783111344990793954887848816154400810997485013516497119649) (5584631334568202781105971277048837679491637239380307620304588717178896127121562064221867876924880546599784356070652616567201) := rfl
  have hBridge3 : q11EdgeS002G012082P00LogY = N3.frac (170709932527) (2369733188079) := rfl
  have hInt4 : (2369733188079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2369733188079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5615635382683061187710241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (170709932527 : Int) * (170709932527 : Int) * (5615635382683061187710241 : Int) = (29141881063372892605729 : Int) * 2369733188079 * 2369733188079 := rfl
  have hBridge8 : (q11EdgeS002G012082P00LogY * q11EdgeS002G012082P00LogY) = N3.frac (29141881063372892605729) (5615635382683061187710241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082P00LogY ^ 2) = (q11EdgeS002G012082P00LogY * q11EdgeS002G012082P00LogY) := pow_two q11EdgeS002G012082P00LogY
  have hBridge10 : (q11EdgeS002G012082P00LogY ^ 2) = N3.frac (29141881063372892605729) (5615635382683061187710241) := hBridge9.trans hBridge8
  have hInt11 : (5584631334568202781105971277048837679491637239380307620304588717178896127121562064221867876924880546599784356070652616567201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5615635382683061187710241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (31361253321641724142043478262685178239672384922679186038251006009232907050422389217972490988893085219033731302289104925924881389282806565370892405441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (21017831543820851586246734122815308325396230424906266713783111344990793954887848816154400810997485013516497119649 : Int) * (29141881063372892605729 : Int) * (31361253321641724142043478262685178239672384922679186038251006009232907050422389217972490988893085219033731302289104925924881389282806565370892405441 : Int) = (612499147060034323476925740576026677600543508822027925285960700249291720492067636733651572699134673043626229475549031703161438695869121 : Int) * 5584631334568202781105971277048837679491637239380307620304588717178896127121562064221867876924880546599784356070652616567201 * 5615635382683061187710241 := rfl
  have hBridge15 : (q11EdgeS002G012082P00LogP5 * (q11EdgeS002G012082P00LogY ^ 2)) = N3.frac (612499147060034323476925740576026677600543508822027925285960700249291720492067636733651572699134673043626229475549031703161438695869121) (31361253321641724142043478262685178239672384922679186038251006009232907050422389217972490988893085219033731302289104925924881389282806565370892405441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31361253321641724142043478262685178239672384922679186038251006009232907050422389217972490988893085219033731302289104925924881389282806565370892405441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (31361253321641724142043478262685178239672384922679186038251006009232907050422389217972490988893085219033731302289104925924881389282806565370892405441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (612499147060034323476925740576026677600543508822027925285960700249291720492067636733651572699134673043626229475549031703161438695869121 : Int) * 31361253321641724142043478262685178239672384922679186038251006009232907050422389217972490988893085219033731302289104925924881389282806565370892405441 = (612499147060034323476925740576026677600543508822027925285960700249291720492067636733651572699134673043626229475549031703161438695869121 : Int) * 31361253321641724142043478262685178239672384922679186038251006009232907050422389217972490988893085219033731302289104925924881389282806565370892405441 := rfl
  have hBridge19 : (q11EdgeS002G012082P00LogP5 * (q11EdgeS002G012082P00LogY ^ 2)) = q11EdgeS002G012082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082P00LogY ^ 2) 5 q11EdgeS002G012082P00LogP5 q11EdgeS002G012082P00LogP6 q11EdgeS002G012082P00LogP5_exact hBridge19
def q11EdgeS002G012082P00LogPositive : QI := ⟨((1682934044423 : Rat) / 1099511627776), ((1682934044425 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G012082P00LogPositive_exact : logPos q11EdgeS002G012082P00LogArgument q11EdgeS002G012082P00LogK = q11EdgeS002G012082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G012082P00LogArgument q11EdgeS002G012082P00LogK q11EdgeS002G012082P00LogDown q11EdgeS002G012082P00LogUp q11EdgeS002G012082P00LogY q11EdgeS002G012082P00LogH0 q11EdgeS002G012082P00LogP6 q11EdgeS002G012082P00LogPositive
    q11EdgeS002G012082P00LogDown_exact q11EdgeS002G012082P00LogUp_exact q11EdgeS002G012082P00LogY_exact q11EdgeS002G012082P00LogH0_exact q11EdgeS002G012082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G012082P00LogDown = N3.frac (1270221560303) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G012082P00LogUp = N3.frac (79388847519) (68719476736) := rfl
  have hBridge6 : q11EdgeS002G012082P00LogY = N3.frac (170709932527) (2369733188079) := rfl
  have hBridge7 : q11EdgeS002G012082P00LogH0 = N3.frac (717937971362309783489087959013616299235807844500747819474982193678809836712250497406627503572030301420090076085942833624867204) (716694354602919356908599647221267502201426779053806144605755552037958336313933798241806377538693003480305659029067085792790795) := rfl
  have hBridge8 : q11EdgeS002G012082P00LogP6 = N3.frac (612499147060034323476925740576026677600543508822027925285960700249291720492067636733651572699134673043626229475549031703161438695869121) (31361253321641724142043478262685178239672384922679186038251006009232907050422389217972490988893085219033731302289104925924881389282806565370892405441) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1270221560303 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1270221560302 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G012082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2369733188079 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2369733188078 rfl
  have hInt15 : (0 : Int) * 2369733188079 ≤ (170709932527 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 170709932527 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G012082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2369733188079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (716694354602919356908599647221267502201426779053806144605755552037958336313933798241806377538693003480305659029067085792790795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1698374397811397415767556295821108951523064231949660374135836792903465593935393217097305391984601268316236571860336276944915937830034932805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (170709932527 : Int) * (717937971362309783489087959013616299235807844500747819474982193678809836712250497406627503572030301420090076085942833624867204 : Int) * (1698374397811397415767556295821108951523064231949660374135836792903465593935393217097305391984601268316236571860336276944915937830034932805 : Int) = (122559142649831161410294184123982579916812198797059968263616586847436073134812169926607569617403744239823049170893597381280267224175144508 : Int) * 2369733188079 * 716694354602919356908599647221267502201426779053806144605755552037958336313933798241806377538693003480305659029067085792790795 := rfl
  have hBridge21 : (q11EdgeS002G012082P00LogY * q11EdgeS002G012082P00LogH0) = N3.frac (122559142649831161410294184123982579916812198797059968263616586847436073134812169926607569617403744239823049170893597381280267224175144508) (1698374397811397415767556295821108951523064231949660374135836792903465593935393217097305391984601268316236571860336276944915937830034932805) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1698374397811397415767556295821108951523064231949660374135836792903465593935393217097305391984601268316236571860336276944915937830034932805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1698374397811397415767556295821108951523064231949660374135836792903465593935393217097305391984601268316236571860336276944915937830034932805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (122559142649831161410294184123982579916812198797059968263616586847436073134812169926607569617403744239823049170893597381280267224175144508 : Int) * (1698374397811397415767556295821108951523064231949660374135836792903465593935393217097305391984601268316236571860336276944915937830034932805 : Int) = (245118285299662322820588368247965159833624397594119936527233173694872146269624339853215139234807488479646098341787194762560534448350289016 : Int) * 1 * 1698374397811397415767556295821108951523064231949660374135836792903465593935393217097305391984601268316236571860336276944915937830034932805 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G012082P00LogY * q11EdgeS002G012082P00LogH0)) = N3.frac (245118285299662322820588368247965159833624397594119936527233173694872146269624339853215139234807488479646098341787194762560534448350289016) (1698374397811397415767556295821108951523064231949660374135836792903465593935393217097305391984601268316236571860336276944915937830034932805) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2369733188079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (31361253321641724142043478262685178239672384922679186038251006009232907050422389217972490988893085219033731302289104925924881389282806565370892405441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (74317802816047171357350952785263083652999197879317799440561302111488483733834524805066146715630710215379036090812617086659312312295079865497036981014989975937839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (170709932527 : Int) * (612499147060034323476925740576026677600543508822027925285960700249291720492067636733651572699134673043626229475549031703161438695869121 : Int) * (74317802816047171357350952785263083652999197879317799440561302111488483733834524805066146715630710215379036090812617086659312312295079865497036981014989975937839 : Int) = (104559688067463509779050085215123020246940764649536216376876148319930261684740609505522006645796715306563639361178393798326873092360064519532798767 : Int) * 2369733188079 * 31361253321641724142043478262685178239672384922679186038251006009232907050422389217972490988893085219033731302289104925924881389282806565370892405441 := rfl
  have hBridge31 : (q11EdgeS002G012082P00LogY * q11EdgeS002G012082P00LogP6) = N3.frac (104559688067463509779050085215123020246940764649536216376876148319930261684740609505522006645796715306563639361178393798326873092360064519532798767) (74317802816047171357350952785263083652999197879317799440561302111488483733834524805066146715630710215379036090812617086659312312295079865497036981014989975937839) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2369733188079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2369733188079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5615635382683061187710241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (170709932527 : Int) * (170709932527 : Int) * (5615635382683061187710241 : Int) = (29141881063372892605729 : Int) * 2369733188079 * 2369733188079 := rfl
  have hBridge36 : (q11EdgeS002G012082P00LogY * q11EdgeS002G012082P00LogY) = N3.frac (29141881063372892605729) (5615635382683061187710241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G012082P00LogY ^ 2) = (q11EdgeS002G012082P00LogY * q11EdgeS002G012082P00LogY) := pow_two q11EdgeS002G012082P00LogY
  have hBridge38 : (q11EdgeS002G012082P00LogY ^ 2) = N3.frac (29141881063372892605729) (5615635382683061187710241) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5615635382683061187710241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5615635382683061187710241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5615635382683061187710241 - (29141881063372892605729 : Int) * 1) * (5615635382683061187710241 : Int) = (5586493501619688295104512 : Int) * 1 * 5615635382683061187710241 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G012082P00LogY ^ 2)) = N3.frac (5586493501619688295104512) (5615635382683061187710241) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (74317802816047171357350952785263083652999197879317799440561302111488483733834524805066146715630710215379036090812617086659312312295079865497036981014989975937839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5615635382683061187710241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (73932136649537322248902950190634232158081453440205885494137886650691287011777770048757079085287290812079459445359290134657290679457561762023830665713215286018048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5586493501619688295104512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (104559688067463509779050085215123020246940764649536216376876148319930261684740609505522006645796715306563639361178393798326873092360064519532798767 : Int) * 5615635382683061187710241 * (73932136649537322248902950190634232158081453440205885494137886650691287011777770048757079085287290812079459445359290134657290679457561762023830665713215286018048 : Int) = (104559688067463509779050085215123020246940764649536216376876148319930261684740609505522006645796715306563639361178393798326873092360064519532798767 : Int) * 74317802816047171357350952785263083652999197879317799440561302111488483733834524805066146715630710215379036090812617086659312312295079865497036981014989975937839 * (5586493501619688295104512 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G012082P00LogY * q11EdgeS002G012082P00LogP6) / ((1 : Rat) - (q11EdgeS002G012082P00LogY ^ 2))) = N3.frac (104559688067463509779050085215123020246940764649536216376876148319930261684740609505522006645796715306563639361178393798326873092360064519532798767) (73932136649537322248902950190634232158081453440205885494137886650691287011777770048757079085287290812079459445359290134657290679457561762023830665713215286018048) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (73932136649537322248902950190634232158081453440205885494137886650691287011777770048757079085287290812079459445359290134657290679457561762023830665713215286018048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (36966068324768661124451475095317116079040726720102942747068943325345643505888885024378539542643645406039729722679645067328645339728780881011915332856607643009024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (104559688067463509779050085215123020246940764649536216376876148319930261684740609505522006645796715306563639361178393798326873092360064519532798767 : Int) * (36966068324768661124451475095317116079040726720102942747068943325345643505888885024378539542643645406039729722679645067328645339728780881011915332856607643009024 : Int) = (104559688067463509779050085215123020246940764649536216376876148319930261684740609505522006645796715306563639361178393798326873092360064519532798767 : Int) * 1 * 73932136649537322248902950190634232158081453440205885494137886650691287011777770048757079085287290812079459445359290134657290679457561762023830665713215286018048 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G012082P00LogY * q11EdgeS002G012082P00LogP6) / ((1 : Rat) - (q11EdgeS002G012082P00LogY ^ 2)))) = N3.frac (104559688067463509779050085215123020246940764649536216376876148319930261684740609505522006645796715306563639361178393798326873092360064519532798767) (36966068324768661124451475095317116079040726720102942747068943325345643505888885024378539542643645406039729722679645067328645339728780881011915332856607643009024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS002G012082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G012082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G012082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G012082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((79388847519 : Int) * 1099511627776 - (1270221560303 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS002G012082P00LogUp - q11EdgeS002G012082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1270221560303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1270221560303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1270221560303 : Int) = (1 : Int) * 1099511627776 * (1270221560303 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G012082P00LogUp - q11EdgeS002G012082P00LogDown) / q11EdgeS002G012082P00LogDown) = N3.frac (1) (1270221560303) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1698374397811397415767556295821108951523064231949660374135836792903465593935393217097305391984601268316236571860336276944915937830034932805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (36966068324768661124451475095317116079040726720102942747068943325345643505888885024378539542643645406039729722679645067328645339728780881011915332856607643009024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (14231936305035934532913817911697089690430679787239632957621543180258072749767220734385737723917803481325295943231663350921528455795580639189587403149793942558474240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((245118285299662322820588368247965159833624397594119936527233173694872146269624339853215139234807488479646098341787194762560534448350289016 : Int) * 36966068324768661124451475095317116079040726720102942747068943325345643505888885024378539542643645406039729722679645067328645339728780881011915332856607643009024 - (104559688067463509779050085215123020246940764649536216376876148319930261684740609505522006645796715306563639361178393798326873092360064519532798767 : Int) * 1698374397811397415767556295821108951523064231949660374135836792903465593935393217097305391984601268316236571860336276944915937830034932805) * (14231936305035934532913817911697089690430679787239632957621543180258072749767220734385737723917803481325295943231663350921528455795580639189587403149793942558474240 : Int) = (2054027561932046248892199055575415706793204083277640301741541937893845019845786025322372771608039223454971333745546883079158252548292304881310493008182359560934993 : Int) * 1698374397811397415767556295821108951523064231949660374135836792903465593935393217097305391984601268316236571860336276944915937830034932805 * 36966068324768661124451475095317116079040726720102942747068943325345643505888885024378539542643645406039729722679645067328645339728780881011915332856607643009024 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G012082P00LogY * q11EdgeS002G012082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G012082P00LogY * q11EdgeS002G012082P00LogP6) / ((1 : Rat) - (q11EdgeS002G012082P00LogY ^ 2))))) = N3.frac (2054027561932046248892199055575415706793204083277640301741541937893845019845786025322372771608039223454971333745546883079158252548292304881310493008182359560934993) (14231936305035934532913817911697089690430679787239632957621543180258072749767220734385737723917803481325295943231663350921528455795580639189587403149793942558474240) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G012082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (14231936305035934532913817911697089690430679787239632957621543180258072749767220734385737723917803481325295943231663350921528455795580639189587403149793942558474240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1357263212684243634501821318788250893633907297824824615251688306833083415009233544767926952735691402561692804644743285267021985606725753706892719569186586624000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((2054027561932046248892199055575415706793204083277640301741541937893845019845786025322372771608039223454971333745546883079158252548292304881310493008182359560934993 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 14231936305035934532913817911697089690430679787239632957621543180258072749767220734385737723917803481325295943231663350921528455795580639189587403149793942558474240) * (1357263212684243634501821318788250893633907297824824615251688306833083415009233544767926952735691402561692804644743285267021985606725753706892719569186586624000000000000000000000 : Int) = (2077453671400147804742109614114802880799431684862819568087911059641255026457504362663019552268414216585781288989054412479807964065922132916363114981285500188299711346500469767041 : Int) * 14231936305035934532913817911697089690430679787239632957621543180258072749767220734385737723917803481325295943231663350921528455795580639189587403149793942558474240 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G012082P00LogY * q11EdgeS002G012082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G012082P00LogY * q11EdgeS002G012082P00LogP6) / ((1 : Rat) - (q11EdgeS002G012082P00LogY ^ 2))))) + ((q11EdgeS002G012082P00LogK : Rat) * L2.lo)) = N3.frac (2077453671400147804742109614114802880799431684862819568087911059641255026457504362663019552268414216585781288989054412479807964065922132916363114981285500188299711346500469767041) (1357263212684243634501821318788250893633907297824824615251688306833083415009233544767926952735691402561692804644743285267021985606725753706892719569186586624000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1698374397811397415767556295821108951523064231949660374135836792903465593935393217097305391984601268316236571860336276944915937830034932805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (36966068324768661124451475095317116079040726720102942747068943325345643505888885024378539542643645406039729722679645067328645339728780881011915332856607643009024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (14231936305035934532913817911697089690430679787239632957621543180258072749767220734385737723917803481325295943231663350921528455795580639189587403149793942558474240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((245118285299662322820588368247965159833624397594119936527233173694872146269624339853215139234807488479646098341787194762560534448350289016 : Int) * 36966068324768661124451475095317116079040726720102942747068943325345643505888885024378539542643645406039729722679645067328645339728780881011915332856607643009024 + (104559688067463509779050085215123020246940764649536216376876148319930261684740609505522006645796715306563639361178393798326873092360064519532798767 : Int) * 1698374397811397415767556295821108951523064231949660374135836792903465593935393217097305391984601268316236571860336276944915937830034932805) * (14231936305035934532913817911697089690430679787239632957621543180258072749767220734385737723917803481325295943231663350921528455795580639189587403149793942558474240 : Int) = (2054027561932126759852011002477945575358819728003230446130322080780455214479992371623870021877358475400088597216332937081466359911517016573591610257862399815985583 : Int) * 1698374397811397415767556295821108951523064231949660374135836792903465593935393217097305391984601268316236571860336276944915937830034932805 * 36966068324768661124451475095317116079040726720102942747068943325345643505888885024378539542643645406039729722679645067328645339728780881011915332856607643009024 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G012082P00LogY * q11EdgeS002G012082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G012082P00LogY * q11EdgeS002G012082P00LogP6) / ((1 : Rat) - (q11EdgeS002G012082P00LogY ^ 2))))) = N3.frac (2054027561932126759852011002477945575358819728003230446130322080780455214479992371623870021877358475400088597216332937081466359911517016573591610257862399815985583) (14231936305035934532913817911697089690430679787239632957621543180258072749767220734385737723917803481325295943231663350921528455795580639189587403149793942558474240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (14231936305035934532913817911697089690430679787239632957621543180258072749767220734385737723917803481325295943231663350921528455795580639189587403149793942558474240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1270221560303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (14231936305035934532913817911697089690430679787239632957621543180258072749767220734385737723917803481325295943231663350921528455795580639189587403149793942558474240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((2054027561932126759852011002477945575358819728003230446130322080780455214479992371623870021877358475400088597216332937081466359911517016573591610257862399815985583 : Int) * 1270221560303 + (1 : Int) * 14231936305035934532913817911697089690430679787239632957621543180258072749767220734385737723917803481325295943231663350921528455795580639189587403149793942558474240) * (14231936305035934532913817911697089690430679787239632957621543180258072749767220734385737723917803481325295943231663350921528455795580639189587403149793942558474240 : Int) = (2054027561943331054244275162544680529386427634941973860298792326604793968968999336786387110856814201032034821318249133528605121929883704952137534215010609805535663 : Int) * 14231936305035934532913817911697089690430679787239632957621543180258072749767220734385737723917803481325295943231663350921528455795580639189587403149793942558474240 * 1270221560303 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G012082P00LogY * q11EdgeS002G012082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G012082P00LogY * q11EdgeS002G012082P00LogP6) / ((1 : Rat) - (q11EdgeS002G012082P00LogY ^ 2))))) + ((q11EdgeS002G012082P00LogUp - q11EdgeS002G012082P00LogDown) / q11EdgeS002G012082P00LogDown)) = N3.frac (2054027561943331054244275162544680529386427634941973860298792326604793968968999336786387110856814201032034821318249133528605121929883704952137534215010609805535663) (14231936305035934532913817911697089690430679787239632957621543180258072749767220734385737723917803481325295943231663350921528455795580639189587403149793942558474240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G012082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (14231936305035934532913817911697089690430679787239632957621543180258072749767220734385737723917803481325295943231663350921528455795580639189587403149793942558474240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1357263212684243634501821318788250893633907297824824615251688306833083415009233544767926952735691402561692804644743285267021985606725753706892719569186586624000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((2054027561943331054244275162544680529386427634941973860298792326604793968968999336786387110856814201032034821318249133528605121929883704952137534215010609805535663 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 14231936305035934532913817911697089690430679787239632957621543180258072749767220734385737723917803481325295943231663350921528455795580639189587403149793942558474240) * (1357263212684243634501821318788250893633907297824824615251688306833083415009233544767926952735691402561692804644743285267021985606725753706892719569186586624000000000000000000000 : Int) = (2077453671401224007647816017806985106185007092605103173466835596182757808805989965788070143236385009265170762238541131364476072173303450700927142588098874852890532117364917159039 : Int) * 14231936305035934532913817911697089690430679787239632957621543180258072749767220734385737723917803481325295943231663350921528455795580639189587403149793942558474240 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G012082P00LogY * q11EdgeS002G012082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G012082P00LogY * q11EdgeS002G012082P00LogP6) / ((1 : Rat) - (q11EdgeS002G012082P00LogY ^ 2))))) + ((q11EdgeS002G012082P00LogUp - q11EdgeS002G012082P00LogDown) / q11EdgeS002G012082P00LogDown)) + ((q11EdgeS002G012082P00LogK : Rat) * L2.hi)) = N3.frac (2077453671401224007647816017806985106185007092605103173466835596182757808805989965788070143236385009265170762238541131364476072173303450700927142588098874852890532117364917159039) (1357263212684243634501821318788250893633907297824824615251688306833083415009233544767926952735691402561692804644743285267021985606725753706892719569186586624000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1357263212684243634501821318788250893633907297824824615251688306833083415009233544767926952735691402561692804644743285267021985606725753706892719569186586624000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1682934044423 : Int) * 1357263212684243634501821318788250893633907297824824615251688306833083415009233544767926952735691402561692804644743285267021985606725753706892719569186586624000000000000000000000 ≤ (2077453671400147804742109614114802880799431684862819568087911059641255026457504362663019552268414216585781288989054412479807964065922132916363114981285500188299711346500469767041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1155355980146818919591466847801635742641722253155660756091274342618577296589928573051732292073107703002825731707643560023493536802289582214331693573216534389668274707925424930816 rfl
  have hInt114 : (2077453671400147804742109614114802880799431684862819568087911059641255026457504362663019552268414216585781288989054412479807964065922132916363114981285500188299711346500469767041 : Int) * 1099511627776 < ((1682934044423 : Int)+1) * 1357263212684243634501821318788250893633907297824824615251688306833083415009233544767926952735691402561692804644743285267021985606725753706892719569186586624000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 201907232537424714910354470986615150992185044669163859160413964214506118419304971716194660662583699558867072937099725243528448804436171492561025995970052234331725292074575069183 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G012082P00LogY * q11EdgeS002G012082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G012082P00LogY * q11EdgeS002G012082P00LogP6) / ((1 : Rat) - (q11EdgeS002G012082P00LogY ^ 2))))) + ((q11EdgeS002G012082P00LogK : Rat) * L2.lo))) = N3.frac (1682934044423) 1099511627776 := root129_rdn_cert (1682934044423 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1357263212684243634501821318788250893633907297824824615251688306833083415009233544767926952735691402561692804644743285267021985606725753706892719569186586624000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1682934044425 : Int)-1) * 1357263212684243634501821318788250893633907297824824615251688306833083415009233544767926952735691402561692804644743285267021985606725753706892719569186586624000000000000000000000 < (2077453671401224007647816017806985106185007092605103173466835596182757808805989965788070143236385009265170762238541131364476072173303450700927142588098874852890532117364917159039 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 981390376133084247827900608321510646120975008950182597853703637001939462106182785828135077877960518863483364437651029417646869233495908969414259716041322526707941330364361867263 rfl
  have hInt118 : (2077453671401224007647816017806985106185007092605103173466835596182757808805989965788070143236385009265170762238541131364476072173303450700927142588098874852890532117364917159039 : Int) * 1099511627776 ≤ (1682934044425 : Int) * 1357263212684243634501821318788250893633907297824824615251688306833083415009233544767926952735691402561692804644743285267021985606725753706892719569186586624000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 375872836551159386673920710466740247512932288874642017397984669831143952903050758939791874857730883698209440207092255849375116373229844737478459853145264097292058669635638132736 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G012082P00LogY * q11EdgeS002G012082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G012082P00LogY * q11EdgeS002G012082P00LogP6) / ((1 : Rat) - (q11EdgeS002G012082P00LogY ^ 2))))) + ((q11EdgeS002G012082P00LogUp - q11EdgeS002G012082P00LogDown) / q11EdgeS002G012082P00LogDown)) + ((q11EdgeS002G012082P00LogK : Rat) * L2.hi))) = N3.frac (1682934044425) 1099511627776 := root129_rup_cert (1682934044425 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G012082P00LogPositive.lo = N3.frac (1682934044423) (1099511627776) := rfl
  have hBridge121 : q11EdgeS002G012082P00LogPositive.hi = N3.frac (1682934044425) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1682934044423 : Int) * 1099511627776 = (1682934044423 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G012082P00LogY * q11EdgeS002G012082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G012082P00LogY * q11EdgeS002G012082P00LogP6) / ((1 : Rat) - (q11EdgeS002G012082P00LogY ^ 2))))) + ((q11EdgeS002G012082P00LogK : Rat) * L2.lo))) = q11EdgeS002G012082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1682934044425 : Int) * 1099511627776 = (1682934044425 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G012082P00LogY * q11EdgeS002G012082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G012082P00LogY * q11EdgeS002G012082P00LogP6) / ((1 : Rat) - (q11EdgeS002G012082P00LogY ^ 2))))) + ((q11EdgeS002G012082P00LogUp - q11EdgeS002G012082P00LogDown) / q11EdgeS002G012082P00LogDown)) + ((q11EdgeS002G012082P00LogK : Rat) * L2.hi))) = q11EdgeS002G012082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G012082P00LogValue : QI := ⟨((1682934044423 : Rat) / 1099511627776), ((1682934044425 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G012082P00LogValue_exact : logI q11EdgeS002G012082P00LogArgument = q11EdgeS002G012082P00LogValue := by
  refine q11LogI082_exact q11EdgeS002G012082P00LogArgument q11EdgeS002G012082P00LogK q11EdgeS002G012082P00LogPositive q11EdgeS002G012082P00LogValue q11EdgeS002G012082P00LogK_exact q11EdgeS002G012082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G012082P00LogArgument = N3.frac (7293488758119464747887535339965033449084001) (1578322228818132263465305328127000025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1578322228818132263465305328127000025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1578322228818132263465305328127000024999999 rfl
  have hInt7 : (0 : Int) * 1578322228818132263465305328127000025000000 < (7293488758119464747887535339965033449084001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7293488758119464747887535339965033449084000 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G012082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G012082P00LogPositive.lo = N3.frac (1682934044423) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G012082P00LogPositive.hi = N3.frac (1682934044425) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G012082P00LogValue.lo = N3.frac (1682934044423) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G012082P00LogValue.hi = N3.frac (1682934044425) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1682934044423 : Int) * 1099511627776 = (1682934044423 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G012082P00LogPositive.lo = q11EdgeS002G012082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1682934044425 : Int) * 1099511627776 = (1682934044425 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G012082P00LogPositive.hi = q11EdgeS002G012082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G012082P00AtanMagnitude : Rat := ((2692973557333479260751 : Rat) / 203426098675000000000)
def q11EdgeS002G012082P00AtanReduced : Rat := ((203426098675000000000 : Rat) / 2692973557333479260751)
def q11EdgeS002G012082P00AtanRatio : Rat := ((203426098675000000000 : Rat) / 2692973557333479260751)
def q11EdgeS002G012082P00AtanDown : Rat := ((20764162377 : Rat) / 274877906944)
def q11EdgeS002G012082P00AtanUp : Rat := ((83056649509 : Rat) / 1099511627776)
def q11EdgeS002G012082P00AtanIndex : Nat := 0
theorem q11EdgeS002G012082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G012082P00AtanArgument = q11EdgeS002G012082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS002G012082P00AtanArgument = N3.frac (2692973557333479260751) (203426098675000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (203426098675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 203426098674999999999 rfl
  have hInt5 : (0 : Int) * 203426098675000000000 ≤ (2692973557333479260751 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2692973557333479260751 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G012082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G012082P00AtanMagnitude = N3.frac (2692973557333479260751) (203426098675000000000) := rfl
  have hInt8 : (203426098675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (203426098675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2692973557333479260751 : Int) * 203426098675000000000 = (2692973557333479260751 : Int) * 203426098675000000000 := rfl
  have hBridge11 : q11EdgeS002G012082P00AtanArgument = q11EdgeS002G012082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G012082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS002G012082P00AtanMagnitude = q11EdgeS002G012082P00AtanReduced := by
  have hBridge1 : q11EdgeS002G012082P00AtanMagnitude = N3.frac (2692973557333479260751) (203426098675000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (203426098675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 203426098674999999999 rfl
  have hInt5 : (1 : Int) * 203426098675000000000 < (2692973557333479260751 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2489547458658479260750 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G012082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (203426098675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2692973557333479260751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2692973557333479260751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 203426098675000000000 * (2692973557333479260751 : Int) = (203426098675000000000 : Int) * 1 * (2692973557333479260751 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G012082P00AtanMagnitude) = N3.frac (203426098675000000000) (2692973557333479260751) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G012082P00AtanReduced = N3.frac (203426098675000000000) (2692973557333479260751) := rfl
  have hInt14 : (2692973557333479260751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2692973557333479260751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (203426098675000000000 : Int) * 2692973557333479260751 = (203426098675000000000 : Int) * 2692973557333479260751 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G012082P00AtanMagnitude) = q11EdgeS002G012082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G012082P00AtanIndex_exact : atIdx q11EdgeS002G012082P00AtanReduced = q11EdgeS002G012082P00AtanIndex := by
  have hBridge1 : q11EdgeS002G012082P00AtanReduced = N3.frac (203426098675000000000) (2692973557333479260751) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2692973557333479260751 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2692973557333479260750 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (203426098675000000000 : Int) * 8 < (1 : Int) * 2692973557333479260751 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1065564767933479260750 rfl
  have hBridge13 : q11EdgeS002G012082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G012082P00AtanIndex]
theorem q11EdgeS002G012082P00AtanRatio_exact : (q11EdgeS002G012082P00AtanReduced - (q11EdgeS002G012082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS002G012082P00AtanReduced * ((q11EdgeS002G012082P00AtanIndex : Rat) / 4)) = q11EdgeS002G012082P00AtanRatio := by
  have hBridge1 : q11EdgeS002G012082P00AtanReduced = N3.frac (203426098675000000000) (2692973557333479260751) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G012082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G012082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G012082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G012082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2692973557333479260751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2692973557333479260751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((203426098675000000000 : Int) * 1 - (0 : Int) * 2692973557333479260751) * (2692973557333479260751 : Int) = (203426098675000000000 : Int) * 2692973557333479260751 * 1 := rfl
  have hBridge16 : (q11EdgeS002G012082P00AtanReduced - ((q11EdgeS002G012082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (203426098675000000000) (2692973557333479260751) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2692973557333479260751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (203426098675000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2692973557333479260751 * 1 := rfl
  have hBridge22 : (q11EdgeS002G012082P00AtanReduced * ((q11EdgeS002G012082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G012082P00AtanReduced * ((q11EdgeS002G012082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2692973557333479260751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2692973557333479260751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (203426098675000000000 : Int) * 1 * (2692973557333479260751 : Int) = (203426098675000000000 : Int) * 2692973557333479260751 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G012082P00AtanReduced - ((q11EdgeS002G012082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G012082P00AtanReduced * ((q11EdgeS002G012082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (203426098675000000000) (2692973557333479260751) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G012082P00AtanRatio = N3.frac (203426098675000000000) (2692973557333479260751) := rfl
  have hInt35 : (2692973557333479260751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2692973557333479260751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (203426098675000000000 : Int) * 2692973557333479260751 = (203426098675000000000 : Int) * 2692973557333479260751 := rfl
  have hBridge38 : ((q11EdgeS002G012082P00AtanReduced - ((q11EdgeS002G012082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G012082P00AtanReduced * ((q11EdgeS002G012082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G012082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G012082P00AtanDown_exact : rdn q11EdgeS002G012082P00AtanRatio = q11EdgeS002G012082P00AtanDown := by
  have hBridge1 : q11EdgeS002G012082P00AtanRatio = N3.frac (203426098675000000000) (2692973557333479260751) := rfl
  have hInt2 : 0 < (2692973557333479260751 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (83056649508 : Int) * 2692973557333479260751 ≤ (203426098675000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 511716762417252139492 rfl
  have hInt4 : (203426098675000000000 : Int) * 1099511627776 < ((83056649508 : Int)+1) * 2692973557333479260751 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2181256794916227121258 rfl
  have hBridge5 : (rdn q11EdgeS002G012082P00AtanRatio) = N3.frac (83056649508) 1099511627776 := root129_rdn_cert (83056649508 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G012082P00AtanDown = N3.frac (20764162377) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (83056649508 : Int) * 274877906944 = (20764162377 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G012082P00AtanRatio) = q11EdgeS002G012082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G012082P00AtanUp_exact : rup q11EdgeS002G012082P00AtanRatio = q11EdgeS002G012082P00AtanUp := by
  have hBridge1 : q11EdgeS002G012082P00AtanRatio = N3.frac (203426098675000000000) (2692973557333479260751) := rfl
  have hInt2 : 0 < (2692973557333479260751 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((83056649509 : Int)-1) * 2692973557333479260751 < (203426098675000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 511716762417252139491 rfl
  have hInt4 : (203426098675000000000 : Int) * 1099511627776 ≤ (83056649509 : Int) * 2692973557333479260751 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2181256794916227121259 rfl
  have hBridge5 : (rup q11EdgeS002G012082P00AtanRatio) = N3.frac (83056649509) 1099511627776 := root129_rup_cert (83056649509 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G012082P00AtanUp = N3.frac (83056649509) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (83056649509 : Int) * 1099511627776 = (83056649509 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G012082P00AtanRatio) = q11EdgeS002G012082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G012082P00AtanH0 : Rat := ((135187649202690664064783402290553571916043048845211969600699481640448609589392179844979882084815460812813556063773611 : Rat) / (55 * 2 ^ 380))
def q11EdgeS002G012082P00AtanH1 : Rat := ((1786479201186358536646284606431610201375100416487391453616989263429352382146596584497907237583 : Rat) / (165 * 2 ^ 304))
def q11EdgeS002G012082P00AtanH2 : Rat := ((4725696208705957121746960703239235305561271129472463286634339022729931 : Rat) / (55 * 2 ^ 228))
def q11EdgeS002G012082P00AtanH3 : Rat := ((62521487039287436696349459561127356910750801511 : Rat) / (77 * 2 ^ 152))
def q11EdgeS002G012082P00AtanH4 : Rat := ((827256147032091756999335 : Rat) / (99 * 2 ^ 76))
def q11EdgeS002G012082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G012082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G012082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G012082P00AtanP1 : Rat := ((431150439218422290129 : Rat) / (1 * 2 ^ 76))
def q11EdgeS002G012082P00AtanP2 : Rat := ((185890701238238453600715730087197050836641 : Rat) / (1 * 2 ^ 152))
def q11EdgeS002G012082P00AtanP3 : Rat := ((80146857485487025534771496802560352666882893141632962685816689 : Rat) / (1 * 2 ^ 228))
def q11EdgeS002G012082P00AtanP4 : Rat := ((34555352806844027346743603109332083628649813319843595214709143800467754918068162881 : Rat) / (1 * 2 ^ 304))
def q11EdgeS002G012082P00AtanP5 : Rat := ((14898555540018343891362950339011534214998438867863654109648713033775437593804447108690205655991810501649 : Rat) / (1 * 2 ^ 380))
def q11EdgeS002G012082P00AtanP6 : Rat := ((6423518764798967657479011326421394999049093535579876739197782112649096122520653457411951482845919375164496574550166910922721 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS002G012082P00AtanH6_exact : hsum (-q11EdgeS002G012082P00AtanDown ^ 2) 6 0 = q11EdgeS002G012082P00AtanH6 := by
  have hBridge1 : q11EdgeS002G012082P00AtanDown = N3.frac (20764162377) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20764162377 : Int) * (20764162377 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (431150439218422290129 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G012082P00AtanDown * q11EdgeS002G012082P00AtanDown) = N3.frac (431150439218422290129) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P00AtanDown ^ 2) = (q11EdgeS002G012082P00AtanDown * q11EdgeS002G012082P00AtanDown) := pow_two q11EdgeS002G012082P00AtanDown
  have hBridge8 : (q11EdgeS002G012082P00AtanDown ^ 2) = N3.frac (431150439218422290129) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G012082P00AtanDown ^ 2)) = N3.frac (-431150439218422290129) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (431150439218422290129) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G012082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G012082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G012082P00AtanH5_exact : hsum (-q11EdgeS002G012082P00AtanDown ^ 2) 5 1 = q11EdgeS002G012082P00AtanH5 := by
  have hBridge1 : q11EdgeS002G012082P00AtanDown = N3.frac (20764162377) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20764162377 : Int) * (20764162377 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (431150439218422290129 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G012082P00AtanDown * q11EdgeS002G012082P00AtanDown) = N3.frac (431150439218422290129) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P00AtanDown ^ 2) = (q11EdgeS002G012082P00AtanDown * q11EdgeS002G012082P00AtanDown) := pow_two q11EdgeS002G012082P00AtanDown
  have hBridge8 : (q11EdgeS002G012082P00AtanDown ^ 2) = N3.frac (431150439218422290129) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G012082P00AtanDown ^ 2)) = N3.frac (-431150439218422290129) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (431150439218422290129) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G012082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G012082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-431150439218422290129 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G012082P00AtanDown ^ 2)) * q11EdgeS002G012082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G012082P00AtanDown ^ 2)) * q11EdgeS002G012082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G012082P00AtanDown ^ 2)) * q11EdgeS002G012082P00AtanH6)) = q11EdgeS002G012082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G012082P00AtanDown ^ 2) 5 0 q11EdgeS002G012082P00AtanH6 q11EdgeS002G012082P00AtanH5 q11EdgeS002G012082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e4da2b8ffc8f66ac : q11EdgeS002G012082P00AtanH4 = N3.frac (827256147032091756999335) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G012082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082P00AtanH4_exact : hsum (-q11EdgeS002G012082P00AtanDown ^ 2) 4 2 = q11EdgeS002G012082P00AtanH4 := by
  have hBridge1 : q11EdgeS002G012082P00AtanDown = N3.frac (20764162377) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20764162377 : Int) * (20764162377 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (431150439218422290129 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G012082P00AtanDown * q11EdgeS002G012082P00AtanDown) = N3.frac (431150439218422290129) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P00AtanDown ^ 2) = (q11EdgeS002G012082P00AtanDown * q11EdgeS002G012082P00AtanDown) := pow_two q11EdgeS002G012082P00AtanDown
  have hBridge8 : (q11EdgeS002G012082P00AtanDown ^ 2) = N3.frac (431150439218422290129) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G012082P00AtanDown ^ 2)) = N3.frac (-431150439218422290129) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (431150439218422290129) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G012082P00AtanH4 = N3.frac (827256147032091756999335) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_e4da2b8ffc8f66ac
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G012082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-431150439218422290129 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-431150439218422290129 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G012082P00AtanDown ^ 2)) * q11EdgeS002G012082P00AtanH5) = N3.frac (-431150439218422290129) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-431150439218422290129 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (827256147032091756999335 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G012082P00AtanDown ^ 2)) * q11EdgeS002G012082P00AtanH5)) = N3.frac (827256147032091756999335) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (827256147032091756999335 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (827256147032091756999335 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G012082P00AtanDown ^ 2)) * q11EdgeS002G012082P00AtanH5)) = q11EdgeS002G012082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G012082P00AtanDown ^ 2) 4 1 q11EdgeS002G012082P00AtanH5 q11EdgeS002G012082P00AtanH4 q11EdgeS002G012082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d7159eee159521f3 : q11EdgeS002G012082P00AtanH3 = N3.frac (62521487039287436696349459561127356910750801511) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G012082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082P00AtanH3_exact : hsum (-q11EdgeS002G012082P00AtanDown ^ 2) 3 3 = q11EdgeS002G012082P00AtanH3 := by
  have hBridge1 : q11EdgeS002G012082P00AtanDown = N3.frac (20764162377) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20764162377 : Int) * (20764162377 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (431150439218422290129 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G012082P00AtanDown * q11EdgeS002G012082P00AtanDown) = N3.frac (431150439218422290129) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P00AtanDown ^ 2) = (q11EdgeS002G012082P00AtanDown * q11EdgeS002G012082P00AtanDown) := pow_two q11EdgeS002G012082P00AtanDown
  have hBridge8 : (q11EdgeS002G012082P00AtanDown ^ 2) = N3.frac (431150439218422290129) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G012082P00AtanDown ^ 2)) = N3.frac (-431150439218422290129) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (431150439218422290129) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G012082P00AtanH3 = N3.frac (62521487039287436696349459561127356910750801511) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_d7159eee159521f3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G012082P00AtanH4 = N3.frac (827256147032091756999335) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_e4da2b8ffc8f66ac
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-431150439218422290129 : Int) * (827256147032091756999335 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-39630205682114010030731870664347012870007135 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G012082P00AtanDown ^ 2)) * q11EdgeS002G012082P00AtanH4) = N3.frac (-39630205682114010030731870664347012870007135) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-39630205682114010030731870664347012870007135 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62521487039287436696349459561127356910750801511 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G012082P00AtanDown ^ 2)) * q11EdgeS002G012082P00AtanH4)) = N3.frac (62521487039287436696349459561127356910750801511) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62521487039287436696349459561127356910750801511 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62521487039287436696349459561127356910750801511 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G012082P00AtanDown ^ 2)) * q11EdgeS002G012082P00AtanH4)) = q11EdgeS002G012082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G012082P00AtanDown ^ 2) 3 2 q11EdgeS002G012082P00AtanH4 q11EdgeS002G012082P00AtanH3 q11EdgeS002G012082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_8f34a6cef6e86392 : q11EdgeS002G012082P00AtanH2 = N3.frac (4725696208705957121746960703239235305561271129472463286634339022729931) (((55 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G012082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082P00AtanH2_exact : hsum (-q11EdgeS002G012082P00AtanDown ^ 2) 2 4 = q11EdgeS002G012082P00AtanH2 := by
  have hBridge1 : q11EdgeS002G012082P00AtanDown = N3.frac (20764162377) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20764162377 : Int) * (20764162377 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (431150439218422290129 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G012082P00AtanDown * q11EdgeS002G012082P00AtanDown) = N3.frac (431150439218422290129) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P00AtanDown ^ 2) = (q11EdgeS002G012082P00AtanDown * q11EdgeS002G012082P00AtanDown) := pow_two q11EdgeS002G012082P00AtanDown
  have hBridge8 : (q11EdgeS002G012082P00AtanDown ^ 2) = N3.frac (431150439218422290129) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G012082P00AtanDown ^ 2)) = N3.frac (-431150439218422290129) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (431150439218422290129) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G012082P00AtanH2 = N3.frac (4725696208705957121746960703239235305561271129472463286634339022729931) (((55 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_8f34a6cef6e86392
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G012082P00AtanH3 = N3.frac (62521487039287436696349459561127356910750801511) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_d7159eee159521f3
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-431150439218422290129 : Int) * (62521487039287436696349459561127356910750801511 : Int) * (((11 * 2 ^ 228 : Nat) : Int) : Int) = (-3850880942511096422886790415243938599773257778935494007979276226417 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G012082P00AtanDown ^ 2)) * q11EdgeS002G012082P00AtanH3) = N3.frac (-3850880942511096422886790415243938599773257778935494007979276226417) (((11 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 228 : Nat) : Int) + (-3850880942511096422886790415243938599773257778935494007979276226417 : Int) * 5) * (((55 * 2 ^ 228 : Nat) : Int) : Int) = (4725696208705957121746960703239235305561271129472463286634339022729931 : Int) * 5 * ((11 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G012082P00AtanDown ^ 2)) * q11EdgeS002G012082P00AtanH3)) = N3.frac (4725696208705957121746960703239235305561271129472463286634339022729931) (((55 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (4725696208705957121746960703239235305561271129472463286634339022729931 : Int) * ((55 * 2 ^ 228 : Nat) : Int) = (4725696208705957121746960703239235305561271129472463286634339022729931 : Int) * ((55 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G012082P00AtanDown ^ 2)) * q11EdgeS002G012082P00AtanH3)) = q11EdgeS002G012082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G012082P00AtanDown ^ 2) 2 3 q11EdgeS002G012082P00AtanH3 q11EdgeS002G012082P00AtanH2 q11EdgeS002G012082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_232e4f57eff9fa13 : q11EdgeS002G012082P00AtanH1 = N3.frac (1786479201186358536646284606431610201375100416487391453616989263429352382146596584497907237583) (((165 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G012082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082P00AtanH1_exact : hsum (-q11EdgeS002G012082P00AtanDown ^ 2) 1 5 = q11EdgeS002G012082P00AtanH1 := by
  have hBridge1 : q11EdgeS002G012082P00AtanDown = N3.frac (20764162377) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20764162377 : Int) * (20764162377 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (431150439218422290129 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G012082P00AtanDown * q11EdgeS002G012082P00AtanDown) = N3.frac (431150439218422290129) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P00AtanDown ^ 2) = (q11EdgeS002G012082P00AtanDown * q11EdgeS002G012082P00AtanDown) := pow_two q11EdgeS002G012082P00AtanDown
  have hBridge8 : (q11EdgeS002G012082P00AtanDown ^ 2) = N3.frac (431150439218422290129) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G012082P00AtanDown ^ 2)) = N3.frac (-431150439218422290129) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (431150439218422290129) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G012082P00AtanH1 = N3.frac (1786479201186358536646284606431610201375100416487391453616989263429352382146596584497907237583) (((165 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_232e4f57eff9fa13
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G012082P00AtanH2 = N3.frac (4725696208705957121746960703239235305561271129472463286634339022729931) (((55 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_8f34a6cef6e86392
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-431150439218422290129 : Int) * (4725696208705957121746960703239235305561271129472463286634339022729931 : Int) * (((55 * 2 ^ 304 : Nat) : Int) : Int) = (-2037485995996406423315866456214193450063923312877482314271444000834387215046572314494151099 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((55 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G012082P00AtanDown ^ 2)) * q11EdgeS002G012082P00AtanH2) = N3.frac (-2037485995996406423315866456214193450063923312877482314271444000834387215046572314494151099) (((55 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 304 : Nat) : Int) + (-2037485995996406423315866456214193450063923312877482314271444000834387215046572314494151099 : Int) * 3) * (((165 * 2 ^ 304 : Nat) : Int) : Int) = (1786479201186358536646284606431610201375100416487391453616989263429352382146596584497907237583 : Int) * 3 * ((55 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G012082P00AtanDown ^ 2)) * q11EdgeS002G012082P00AtanH2)) = N3.frac (1786479201186358536646284606431610201375100416487391453616989263429352382146596584497907237583) (((165 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (1786479201186358536646284606431610201375100416487391453616989263429352382146596584497907237583 : Int) * ((165 * 2 ^ 304 : Nat) : Int) = (1786479201186358536646284606431610201375100416487391453616989263429352382146596584497907237583 : Int) * ((165 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G012082P00AtanDown ^ 2)) * q11EdgeS002G012082P00AtanH2)) = q11EdgeS002G012082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G012082P00AtanDown ^ 2) 1 4 q11EdgeS002G012082P00AtanH2 q11EdgeS002G012082P00AtanH1 q11EdgeS002G012082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f91f7d3ccc45496d : q11EdgeS002G012082P00AtanH0 = N3.frac (135187649202690664064783402290553571916043048845211969600699481640448609589392179844979882084815460812813556063773611) (((55 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G012082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082P00AtanH0_exact : hsum (-q11EdgeS002G012082P00AtanDown ^ 2) 0 6 = q11EdgeS002G012082P00AtanH0 := by
  have hBridge1 : q11EdgeS002G012082P00AtanDown = N3.frac (20764162377) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20764162377 : Int) * (20764162377 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (431150439218422290129 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G012082P00AtanDown * q11EdgeS002G012082P00AtanDown) = N3.frac (431150439218422290129) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P00AtanDown ^ 2) = (q11EdgeS002G012082P00AtanDown * q11EdgeS002G012082P00AtanDown) := pow_two q11EdgeS002G012082P00AtanDown
  have hBridge8 : (q11EdgeS002G012082P00AtanDown ^ 2) = N3.frac (431150439218422290129) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G012082P00AtanDown ^ 2)) = N3.frac (-431150439218422290129) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (431150439218422290129) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G012082P00AtanH0 = N3.frac (135187649202690664064783402290553571916043048845211969600699481640448609589392179844979882084815460812813556063773611) (((55 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_f91f7d3ccc45496d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G012082P00AtanH1 = N3.frac (1786479201186358536646284606431610201375100416487391453616989263429352382146596584497907237583) (((165 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_232e4f57eff9fa13
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-431150439218422290129 : Int) * (1786479201186358536646284606431610201375100416487391453616989263429352382146596584497907237583 : Int) * (((55 * 2 ^ 380 : Nat) : Int) : Int) = (-256747097415358227425798053690100538918554897013003320372776936646059000129481631756658166351436702459227652906069 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((165 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G012082P00AtanDown ^ 2)) * q11EdgeS002G012082P00AtanH1) = N3.frac (-256747097415358227425798053690100538918554897013003320372776936646059000129481631756658166351436702459227652906069) (((55 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 380 : Nat) : Int) + (-256747097415358227425798053690100538918554897013003320372776936646059000129481631756658166351436702459227652906069 : Int) * 1) * (((55 * 2 ^ 380 : Nat) : Int) : Int) = (135187649202690664064783402290553571916043048845211969600699481640448609589392179844979882084815460812813556063773611 : Int) * 1 * ((55 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G012082P00AtanDown ^ 2)) * q11EdgeS002G012082P00AtanH1)) = N3.frac (135187649202690664064783402290553571916043048845211969600699481640448609589392179844979882084815460812813556063773611) (((55 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (135187649202690664064783402290553571916043048845211969600699481640448609589392179844979882084815460812813556063773611 : Int) * ((55 * 2 ^ 380 : Nat) : Int) = (135187649202690664064783402290553571916043048845211969600699481640448609589392179844979882084815460812813556063773611 : Int) * ((55 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G012082P00AtanDown ^ 2)) * q11EdgeS002G012082P00AtanH1)) = q11EdgeS002G012082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G012082P00AtanDown ^ 2) 0 5 q11EdgeS002G012082P00AtanH1 q11EdgeS002G012082P00AtanH0 q11EdgeS002G012082P00AtanH1_exact hBridge33
theorem q11EdgeS002G012082P00AtanP0_exact : (q11EdgeS002G012082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G012082P00AtanP0 := by
  have hBridge1 : q11EdgeS002G012082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G012082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c67815c47ae3bd95 : q11EdgeS002G012082P00AtanP1 = N3.frac (431150439218422290129) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G012082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082P00AtanP1_exact : (q11EdgeS002G012082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G012082P00AtanP1 := by
  have hBridge1 : q11EdgeS002G012082P00AtanP1 = N3.frac (431150439218422290129) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_c67815c47ae3bd95
  have hBridge2 : q11EdgeS002G012082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G012082P00AtanDown = N3.frac (20764162377) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20764162377 : Int) * (20764162377 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (431150439218422290129 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G012082P00AtanDown * q11EdgeS002G012082P00AtanDown) = N3.frac (431150439218422290129) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082P00AtanDown ^ 2) = (q11EdgeS002G012082P00AtanDown * q11EdgeS002G012082P00AtanDown) := pow_two q11EdgeS002G012082P00AtanDown
  have hBridge10 : (q11EdgeS002G012082P00AtanDown ^ 2) = N3.frac (431150439218422290129) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (431150439218422290129 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (431150439218422290129 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G012082P00AtanP0 * (q11EdgeS002G012082P00AtanDown ^ 2)) = N3.frac (431150439218422290129) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (431150439218422290129 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (431150439218422290129 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G012082P00AtanP0 * (q11EdgeS002G012082P00AtanDown ^ 2)) = q11EdgeS002G012082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082P00AtanDown ^ 2) 0 q11EdgeS002G012082P00AtanP0 q11EdgeS002G012082P00AtanP1 q11EdgeS002G012082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_7831dcaa324886a0 : q11EdgeS002G012082P00AtanP2 = N3.frac (185890701238238453600715730087197050836641) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G012082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082P00AtanP2_exact : (q11EdgeS002G012082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G012082P00AtanP2 := by
  have hBridge1 : q11EdgeS002G012082P00AtanP2 = N3.frac (185890701238238453600715730087197050836641) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_7831dcaa324886a0
  have hBridge2 : q11EdgeS002G012082P00AtanP1 = N3.frac (431150439218422290129) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_c67815c47ae3bd95
  have hBridge3 : q11EdgeS002G012082P00AtanDown = N3.frac (20764162377) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20764162377 : Int) * (20764162377 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (431150439218422290129 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G012082P00AtanDown * q11EdgeS002G012082P00AtanDown) = N3.frac (431150439218422290129) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082P00AtanDown ^ 2) = (q11EdgeS002G012082P00AtanDown * q11EdgeS002G012082P00AtanDown) := pow_two q11EdgeS002G012082P00AtanDown
  have hBridge10 : (q11EdgeS002G012082P00AtanDown ^ 2) = N3.frac (431150439218422290129) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (431150439218422290129 : Int) * (431150439218422290129 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (185890701238238453600715730087197050836641 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G012082P00AtanP1 * (q11EdgeS002G012082P00AtanDown ^ 2)) = N3.frac (185890701238238453600715730087197050836641) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (185890701238238453600715730087197050836641 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (185890701238238453600715730087197050836641 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G012082P00AtanP1 * (q11EdgeS002G012082P00AtanDown ^ 2)) = q11EdgeS002G012082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082P00AtanDown ^ 2) 1 q11EdgeS002G012082P00AtanP1 q11EdgeS002G012082P00AtanP2 q11EdgeS002G012082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_9075628a3618e51d : q11EdgeS002G012082P00AtanP3 = N3.frac (80146857485487025534771496802560352666882893141632962685816689) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G012082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082P00AtanP3_exact : (q11EdgeS002G012082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G012082P00AtanP3 := by
  have hBridge1 : q11EdgeS002G012082P00AtanP3 = N3.frac (80146857485487025534771496802560352666882893141632962685816689) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_9075628a3618e51d
  have hBridge2 : q11EdgeS002G012082P00AtanP2 = N3.frac (185890701238238453600715730087197050836641) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_7831dcaa324886a0
  have hBridge3 : q11EdgeS002G012082P00AtanDown = N3.frac (20764162377) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20764162377 : Int) * (20764162377 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (431150439218422290129 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G012082P00AtanDown * q11EdgeS002G012082P00AtanDown) = N3.frac (431150439218422290129) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082P00AtanDown ^ 2) = (q11EdgeS002G012082P00AtanDown * q11EdgeS002G012082P00AtanDown) := pow_two q11EdgeS002G012082P00AtanDown
  have hBridge10 : (q11EdgeS002G012082P00AtanDown ^ 2) = N3.frac (431150439218422290129) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (185890701238238453600715730087197050836641 : Int) * (431150439218422290129 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (80146857485487025534771496802560352666882893141632962685816689 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G012082P00AtanP2 * (q11EdgeS002G012082P00AtanDown ^ 2)) = N3.frac (80146857485487025534771496802560352666882893141632962685816689) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (80146857485487025534771496802560352666882893141632962685816689 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (80146857485487025534771496802560352666882893141632962685816689 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G012082P00AtanP2 * (q11EdgeS002G012082P00AtanDown ^ 2)) = q11EdgeS002G012082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082P00AtanDown ^ 2) 2 q11EdgeS002G012082P00AtanP2 q11EdgeS002G012082P00AtanP3 q11EdgeS002G012082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_18489c79bc5930a7 : q11EdgeS002G012082P00AtanP4 = N3.frac (34555352806844027346743603109332083628649813319843595214709143800467754918068162881) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G012082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082P00AtanP4_exact : (q11EdgeS002G012082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G012082P00AtanP4 := by
  have hBridge1 : q11EdgeS002G012082P00AtanP4 = N3.frac (34555352806844027346743603109332083628649813319843595214709143800467754918068162881) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_18489c79bc5930a7
  have hBridge2 : q11EdgeS002G012082P00AtanP3 = N3.frac (80146857485487025534771496802560352666882893141632962685816689) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_9075628a3618e51d
  have hBridge3 : q11EdgeS002G012082P00AtanDown = N3.frac (20764162377) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20764162377 : Int) * (20764162377 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (431150439218422290129 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G012082P00AtanDown * q11EdgeS002G012082P00AtanDown) = N3.frac (431150439218422290129) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082P00AtanDown ^ 2) = (q11EdgeS002G012082P00AtanDown * q11EdgeS002G012082P00AtanDown) := pow_two q11EdgeS002G012082P00AtanDown
  have hBridge10 : (q11EdgeS002G012082P00AtanDown ^ 2) = N3.frac (431150439218422290129) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (80146857485487025534771496802560352666882893141632962685816689 : Int) * (431150439218422290129 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (34555352806844027346743603109332083628649813319843595214709143800467754918068162881 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G012082P00AtanP3 * (q11EdgeS002G012082P00AtanDown ^ 2)) = N3.frac (34555352806844027346743603109332083628649813319843595214709143800467754918068162881) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (34555352806844027346743603109332083628649813319843595214709143800467754918068162881 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (34555352806844027346743603109332083628649813319843595214709143800467754918068162881 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G012082P00AtanP3 * (q11EdgeS002G012082P00AtanDown ^ 2)) = q11EdgeS002G012082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082P00AtanDown ^ 2) 3 q11EdgeS002G012082P00AtanP3 q11EdgeS002G012082P00AtanP4 q11EdgeS002G012082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0827c1ebd794f2bc : q11EdgeS002G012082P00AtanP5 = N3.frac (14898555540018343891362950339011534214998438867863654109648713033775437593804447108690205655991810501649) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G012082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082P00AtanP5_exact : (q11EdgeS002G012082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G012082P00AtanP5 := by
  have hBridge1 : q11EdgeS002G012082P00AtanP5 = N3.frac (14898555540018343891362950339011534214998438867863654109648713033775437593804447108690205655991810501649) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_0827c1ebd794f2bc
  have hBridge2 : q11EdgeS002G012082P00AtanP4 = N3.frac (34555352806844027346743603109332083628649813319843595214709143800467754918068162881) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_18489c79bc5930a7
  have hBridge3 : q11EdgeS002G012082P00AtanDown = N3.frac (20764162377) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20764162377 : Int) * (20764162377 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (431150439218422290129 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G012082P00AtanDown * q11EdgeS002G012082P00AtanDown) = N3.frac (431150439218422290129) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082P00AtanDown ^ 2) = (q11EdgeS002G012082P00AtanDown * q11EdgeS002G012082P00AtanDown) := pow_two q11EdgeS002G012082P00AtanDown
  have hBridge10 : (q11EdgeS002G012082P00AtanDown ^ 2) = N3.frac (431150439218422290129) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (34555352806844027346743603109332083628649813319843595214709143800467754918068162881 : Int) * (431150439218422290129 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (14898555540018343891362950339011534214998438867863654109648713033775437593804447108690205655991810501649 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G012082P00AtanP4 * (q11EdgeS002G012082P00AtanDown ^ 2)) = N3.frac (14898555540018343891362950339011534214998438867863654109648713033775437593804447108690205655991810501649) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14898555540018343891362950339011534214998438867863654109648713033775437593804447108690205655991810501649 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (14898555540018343891362950339011534214998438867863654109648713033775437593804447108690205655991810501649 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G012082P00AtanP4 * (q11EdgeS002G012082P00AtanDown ^ 2)) = q11EdgeS002G012082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082P00AtanDown ^ 2) 4 q11EdgeS002G012082P00AtanP4 q11EdgeS002G012082P00AtanP5 q11EdgeS002G012082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_41c34b853455859e : q11EdgeS002G012082P00AtanP6 = N3.frac (6423518764798967657479011326421394999049093535579876739197782112649096122520653457411951482845919375164496574550166910922721) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS002G012082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082P00AtanP6_exact : (q11EdgeS002G012082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G012082P00AtanP6 := by
  have hBridge1 : q11EdgeS002G012082P00AtanP6 = N3.frac (6423518764798967657479011326421394999049093535579876739197782112649096122520653457411951482845919375164496574550166910922721) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_41c34b853455859e
  have hBridge2 : q11EdgeS002G012082P00AtanP5 = N3.frac (14898555540018343891362950339011534214998438867863654109648713033775437593804447108690205655991810501649) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_0827c1ebd794f2bc
  have hBridge3 : q11EdgeS002G012082P00AtanDown = N3.frac (20764162377) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20764162377 : Int) * (20764162377 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (431150439218422290129 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G012082P00AtanDown * q11EdgeS002G012082P00AtanDown) = N3.frac (431150439218422290129) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082P00AtanDown ^ 2) = (q11EdgeS002G012082P00AtanDown * q11EdgeS002G012082P00AtanDown) := pow_two q11EdgeS002G012082P00AtanDown
  have hBridge10 : (q11EdgeS002G012082P00AtanDown ^ 2) = N3.frac (431150439218422290129) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14898555540018343891362950339011534214998438867863654109648713033775437593804447108690205655991810501649 : Int) * (431150439218422290129 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (6423518764798967657479011326421394999049093535579876739197782112649096122520653457411951482845919375164496574550166910922721 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G012082P00AtanP5 * (q11EdgeS002G012082P00AtanDown ^ 2)) = N3.frac (6423518764798967657479011326421394999049093535579876739197782112649096122520653457411951482845919375164496574550166910922721) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6423518764798967657479011326421394999049093535579876739197782112649096122520653457411951482845919375164496574550166910922721 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (6423518764798967657479011326421394999049093535579876739197782112649096122520653457411951482845919375164496574550166910922721 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G012082P00AtanP5 * (q11EdgeS002G012082P00AtanDown ^ 2)) = q11EdgeS002G012082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082P00AtanDown ^ 2) 5 q11EdgeS002G012082P00AtanP5 q11EdgeS002G012082P00AtanP6 q11EdgeS002G012082P00AtanP5_exact hBridge19
def q11EdgeS002G012082P00AtanSeries : QI := ⟨((2757239269947312221018944443400043153398098906314388857471972442463334497454316423474108915353496801018977294504689824835395013849106560880180495136561 : Rat) / (715 * 2 ^ 494)), ((2757239269980587032731244453857562416053115629765981068362288535476436787251958061611304137317745146803263843710747872082773290346006897956817595254991 : Rat) / (715 * 2 ^ 494))⟩
def q11EdgeS002G012082P00AtanShifted : QI := ⟨((2757239269947312221018944443400043153398098906314388857471972442463334497454316423474108915353496801018977294504689824835395013849106560880180495136561 : Rat) / (715 * 2 ^ 494)), ((2757239269980587032731244453857562416053115629765981068362288535476436787251958061611304137317745146803263843710747872082773290346006897956817595254991 : Rat) / (715 * 2 ^ 494))⟩
def q11EdgeS002G012082P00AtanPositive : QI := ⟨((1043064920902456756545235754198026528943948168225245011757484863162443649275185199113446952782612590009049803690951946821783034801115219278511306481314205600320579501 : Rat) / (13637542724609375 * 2 ^ 494)), ((1043064920903091423214988820526942464697299088743601742834367560883997244093733112987156444431244462443636695142207274995911158797241170338199256526104431904901044307 : Rat) / (13637542724609375 * 2 ^ 494))⟩
def q11EdgeS002G012082P00AtanValue : QI := ⟨((1644209618057 : Rat) / 1099511627776), ((1644209618059 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_69ca78539f96da79 : q11EdgeS002G012082P00AtanSeries.lo = N3.frac (2757239269947312221018944443400043153398098906314388857471972442463334497454316423474108915353496801018977294504689824835395013849106560880180495136561) (((715 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G012082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5fe8106d1acac2ed : q11EdgeS002G012082P00AtanSeries.hi = N3.frac (2757239269980587032731244453857562416053115629765981068362288535476436787251958061611304137317745146803263843710747872082773290346006897956817595254991) (((715 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G012082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082P00AtanSeries_exact : atser q11EdgeS002G012082P00AtanRatio = q11EdgeS002G012082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G012082P00AtanRatio q11EdgeS002G012082P00AtanDown q11EdgeS002G012082P00AtanUp q11EdgeS002G012082P00AtanH0 q11EdgeS002G012082P00AtanP6 q11EdgeS002G012082P00AtanSeries
    q11EdgeS002G012082P00AtanDown_exact q11EdgeS002G012082P00AtanUp_exact q11EdgeS002G012082P00AtanH0_exact q11EdgeS002G012082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G012082P00AtanDown = N3.frac (20764162377) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G012082P00AtanUp = N3.frac (83056649509) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G012082P00AtanH0 = N3.frac (135187649202690664064783402290553571916043048845211969600699481640448609589392179844979882084815460812813556063773611) (((55 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_f91f7d3ccc45496d
  have hBridge7 : q11EdgeS002G012082P00AtanP6 = N3.frac (6423518764798967657479011326421394999049093535579876739197782112649096122520653457411951482845919375164496574550166910922721) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_41c34b853455859e
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (20764162377 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20764162377 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G012082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (20764162377 : Int) * (135187649202690664064783402290553571916043048845211969600699481640448609589392179844979882084815460812813556063773611 : Int) * (((55 * 2 ^ 418 : Nat) : Int) : Int) = (2807058299409583533943121412495568100482064877544123675772911889562005260638018519035148959907421514397341080334988226171633347 : Int) * 274877906944 * ((55 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G012082P00AtanDown * q11EdgeS002G012082P00AtanH0) = N3.frac (2807058299409583533943121412495568100482064877544123675772911889562005260638018519035148959907421514397341080334988226171633347) (((55 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (20764162377 : Int) * (6423518764798967657479011326421394999049093535579876739197782112649096122520653457411951482845919375164496574550166910922721 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (133378986663992236201865509651235996087111138767441587466348028505311937510299934925848214770258599977765987959419951470851873742667817 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G012082P00AtanDown * q11EdgeS002G012082P00AtanP6) = N3.frac (133378986663992236201865509651235996087111138767441587466348028505311937510299934925848214770258599977765987959419951470851873742667817) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (133378986663992236201865509651235996087111138767441587466348028505311937510299934925848214770258599977765987959419951470851873742667817 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (133378986663992236201865509651235996087111138767441587466348028505311937510299934925848214770258599977765987959419951470851873742667817 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G012082P00AtanDown * q11EdgeS002G012082P00AtanP6) / (13 : Rat)) = N3.frac (133378986663992236201865509651235996087111138767441587466348028505311937510299934925848214770258599977765987959419951470851873742667817) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((55 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : ((2807058299409583533943121412495568100482064877544123675772911889562005260638018519035148959907421514397341080334988226171633347 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (133378986663992236201865509651235996087111138767441587466348028505311937510299934925848214770258599977765987959419951470851873742667817 : Int) * ((55 * 2 ^ 418 : Nat) : Int)) * (((715 * 2 ^ 494 : Nat) : Int) : Int) = (2757239269947312221018944443400043153398098906314388857471972442463334497454316423474108915353496801018977294504689824835395013849106560880180495136561 : Int) * ((55 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G012082P00AtanDown * q11EdgeS002G012082P00AtanH0) - ((q11EdgeS002G012082P00AtanDown * q11EdgeS002G012082P00AtanP6) / (13 : Rat))) = N3.frac (2757239269947312221018944443400043153398098906314388857471972442463334497454316423474108915353496801018977294504689824835395013849106560880180495136561) (((715 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((55 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt37 : ((2807058299409583533943121412495568100482064877544123675772911889562005260638018519035148959907421514397341080334988226171633347 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (133378986663992236201865509651235996087111138767441587466348028505311937510299934925848214770258599977765987959419951470851873742667817 : Int) * ((55 * 2 ^ 418 : Nat) : Int)) * (((715 * 2 ^ 494 : Nat) : Int) : Int) = (2757239269947326892707477482546025358604160542273958439697236861037955795737452007787235048346338644322602022950687379094070550043768354586292188596431 : Int) * ((55 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G012082P00AtanDown * q11EdgeS002G012082P00AtanH0) + ((q11EdgeS002G012082P00AtanDown * q11EdgeS002G012082P00AtanP6) / (13 : Rat))) = N3.frac (2757239269947326892707477482546025358604160542273958439697236861037955795737452007787235048346338644322602022950687379094070550043768354586292188596431) (((715 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((83056649509 : Int) * 274877906944 - (20764162377 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS002G012082P00AtanUp - q11EdgeS002G012082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt47 : ((2757239269947326892707477482546025358604160542273958439697236861037955795737452007787235048346338644322602022950687379094070550043768354586292188596431 : Int) * 1099511627776 + (1 : Int) * ((715 * 2 ^ 494 : Nat) : Int)) * (((715 * 2 ^ 494 : Nat) : Int) : Int) = (2757239269980587032731244453857562416053115629765981068362288535476436787251958061611304137317745146803263843710747872082773290346006897956817595254991 : Int) * ((715 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G012082P00AtanDown * q11EdgeS002G012082P00AtanH0) + ((q11EdgeS002G012082P00AtanDown * q11EdgeS002G012082P00AtanP6) / (13 : Rat))) + (q11EdgeS002G012082P00AtanUp - q11EdgeS002G012082P00AtanDown)) = N3.frac (2757239269980587032731244453857562416053115629765981068362288535476436787251958061611304137317745146803263843710747872082773290346006897956817595254991) (((715 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G012082P00AtanSeries.lo = N3.frac (2757239269947312221018944443400043153398098906314388857471972442463334497454316423474108915353496801018977294504689824835395013849106560880180495136561) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_69ca78539f96da79
  have hBridge52 : q11EdgeS002G012082P00AtanSeries.hi = N3.frac (2757239269980587032731244453857562416053115629765981068362288535476436787251958061611304137317745146803263843710747872082773290346006897956817595254991) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5fe8106d1acac2ed
  have hInt53 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt54 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt55 : (2757239269947312221018944443400043153398098906314388857471972442463334497454316423474108915353496801018977294504689824835395013849106560880180495136561 : Int) * ((715 * 2 ^ 494 : Nat) : Int) = (2757239269947312221018944443400043153398098906314388857471972442463334497454316423474108915353496801018977294504689824835395013849106560880180495136561 : Int) * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G012082P00AtanDown * q11EdgeS002G012082P00AtanH0) - ((q11EdgeS002G012082P00AtanDown * q11EdgeS002G012082P00AtanP6) / (13 : Rat))) = q11EdgeS002G012082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt58 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt59 : (2757239269980587032731244453857562416053115629765981068362288535476436787251958061611304137317745146803263843710747872082773290346006897956817595254991 : Int) * ((715 * 2 ^ 494 : Nat) : Int) = (2757239269980587032731244453857562416053115629765981068362288535476436787251958061611304137317745146803263843710747872082773290346006897956817595254991 : Int) * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G012082P00AtanDown * q11EdgeS002G012082P00AtanH0) + ((q11EdgeS002G012082P00AtanDown * q11EdgeS002G012082P00AtanP6) / (13 : Rat))) + (q11EdgeS002G012082P00AtanUp - q11EdgeS002G012082P00AtanDown)) = q11EdgeS002G012082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_b4e297d3ab1231f3 : q11EdgeS002G012082P00AtanShifted.lo = N3.frac (2757239269947312221018944443400043153398098906314388857471972442463334497454316423474108915353496801018977294504689824835395013849106560880180495136561) (((715 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G012082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1217b1cf4ecba633 : q11EdgeS002G012082P00AtanShifted.hi = N3.frac (2757239269980587032731244453857562416053115629765981068362288535476436787251958061611304137317745146803263843710747872082773290346006897956817595254991) (((715 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G012082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082P00AtanShifted_exact : atanS q11EdgeS002G012082P00AtanReduced = q11EdgeS002G012082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G012082P00AtanReduced q11EdgeS002G012082P00AtanRatio q11EdgeS002G012082P00AtanIndex q11EdgeS002G012082P00AtanSeries q11EdgeS002G012082P00AtanShifted
    q11EdgeS002G012082P00AtanIndex_exact q11EdgeS002G012082P00AtanRatio_exact q11EdgeS002G012082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G012082P00AtanSeries.lo = N3.frac (2757239269947312221018944443400043153398098906314388857471972442463334497454316423474108915353496801018977294504689824835395013849106560880180495136561) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_69ca78539f96da79
  have hBridge5 : q11EdgeS002G012082P00AtanSeries.hi = N3.frac (2757239269980587032731244453857562416053115629765981068362288535476436787251958061611304137317745146803263843710747872082773290346006897956817595254991) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5fe8106d1acac2ed
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt8 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt9 : ((0 : Int) * ((715 * 2 ^ 494 : Nat) : Int) + (2757239269947312221018944443400043153398098906314388857471972442463334497454316423474108915353496801018977294504689824835395013849106560880180495136561 : Int) * 1) * (((715 * 2 ^ 494 : Nat) : Int) : Int) = (2757239269947312221018944443400043153398098906314388857471972442463334497454316423474108915353496801018977294504689824835395013849106560880180495136561 : Int) * 1 * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G012082P00AtanSeries.lo) = N3.frac (2757239269947312221018944443400043153398098906314388857471972442463334497454316423474108915353496801018977294504689824835395013849106560880180495136561) (((715 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt13 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt14 : ((0 : Int) * ((715 * 2 ^ 494 : Nat) : Int) + (2757239269980587032731244453857562416053115629765981068362288535476436787251958061611304137317745146803263843710747872082773290346006897956817595254991 : Int) * 1) * (((715 * 2 ^ 494 : Nat) : Int) : Int) = (2757239269980587032731244453857562416053115629765981068362288535476436787251958061611304137317745146803263843710747872082773290346006897956817595254991 : Int) * 1 * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G012082P00AtanSeries.hi) = N3.frac (2757239269980587032731244453857562416053115629765981068362288535476436787251958061611304137317745146803263843710747872082773290346006897956817595254991) (((715 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G012082P00AtanShifted.lo = N3.frac (2757239269947312221018944443400043153398098906314388857471972442463334497454316423474108915353496801018977294504689824835395013849106560880180495136561) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b4e297d3ab1231f3
  have hBridge17 : q11EdgeS002G012082P00AtanShifted.hi = N3.frac (2757239269980587032731244453857562416053115629765981068362288535476436787251958061611304137317745146803263843710747872082773290346006897956817595254991) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1217b1cf4ecba633
  have hInt18 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt19 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt20 : (2757239269947312221018944443400043153398098906314388857471972442463334497454316423474108915353496801018977294504689824835395013849106560880180495136561 : Int) * ((715 * 2 ^ 494 : Nat) : Int) = (2757239269947312221018944443400043153398098906314388857471972442463334497454316423474108915353496801018977294504689824835395013849106560880180495136561 : Int) * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G012082P00AtanSeries.lo) = q11EdgeS002G012082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt23 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt24 : (2757239269980587032731244453857562416053115629765981068362288535476436787251958061611304137317745146803263843710747872082773290346006897956817595254991 : Int) * ((715 * 2 ^ 494 : Nat) : Int) = (2757239269980587032731244453857562416053115629765981068362288535476436787251958061611304137317745146803263843710747872082773290346006897956817595254991 : Int) * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G012082P00AtanSeries.hi) = q11EdgeS002G012082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G012082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_b0becc86f7a5c350 : q11EdgeS002G012082P00AtanPositive.lo = N3.frac (1043064920902456756545235754198026528943948168225245011757484863162443649275185199113446952782612590009049803690951946821783034801115219278511306481314205600320579501) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G012082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_dbc8ce1562a41340 : q11EdgeS002G012082P00AtanPositive.hi = N3.frac (1043064920903091423214988820526942464697299088743601742834367560883997244093733112987156444431244462443636695142207274995911158797241170338199256526104431904901044307) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G012082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082P00AtanPositive_exact : atanP q11EdgeS002G012082P00AtanMagnitude = q11EdgeS002G012082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G012082P00AtanMagnitude q11EdgeS002G012082P00AtanReduced q11EdgeS002G012082P00AtanShifted q11EdgeS002G012082P00AtanPositive
    q11EdgeS002G012082P00AtanReduced_exact q11EdgeS002G012082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G012082P00AtanMagnitude = N3.frac (2692973557333479260751) (203426098675000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (203426098675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 203426098674999999999 rfl
  have hInt7 : (1 : Int) * 203426098675000000000 < (2692973557333479260751 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2489547458658479260750 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G012082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G012082P00AtanShifted.lo = N3.frac (2757239269947312221018944443400043153398098906314388857471972442463334497454316423474108915353496801018977294504689824835395013849106560880180495136561) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b4e297d3ab1231f3
  have hBridge24 : q11EdgeS002G012082P00AtanShifted.hi = N3.frac (2757239269980587032731244453857562416053115629765981068362288535476436787251958061611304137317745146803263843710747872082773290346006897956817595254991) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1217b1cf4ecba633
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt33 : ((157079632679489661923 : Int) * ((715 * 2 ^ 494 : Nat) : Int) - (2757239269980587032731244453857562416053115629765981068362288535476436787251958061611304137317745146803263843710747872082773290346006897956817595254991 : Int) * 100000000000000000000) * (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) = (1043064920902456756545235754198026528943948168225245011757484863162443649275185199113446952782612590009049803690951946821783034801115219278511306481314205600320579501 : Int) * 100000000000000000000 * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G012082P00AtanShifted.hi) = N3.frac (1043064920902456756545235754198026528943948168225245011757484863162443649275185199113446952782612590009049803690951946821783034801115219278511306481314205600320579501) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt42 : (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt43 : ((314159265358979323847 : Int) * ((715 * 2 ^ 494 : Nat) : Int) - (2757239269947312221018944443400043153398098906314388857471972442463334497454316423474108915353496801018977294504689824835395013849106560880180495136561 : Int) * 200000000000000000000) * (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) = (1043064920903091423214988820526942464697299088743601742834367560883997244093733112987156444431244462443636695142207274995911158797241170338199256526104431904901044307 : Int) * 200000000000000000000 * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G012082P00AtanShifted.lo) = N3.frac (1043064920903091423214988820526942464697299088743601742834367560883997244093733112987156444431244462443636695142207274995911158797241170338199256526104431904901044307) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G012082P00AtanPositive.lo = N3.frac (1043064920902456756545235754198026528943948168225245011757484863162443649275185199113446952782612590009049803690951946821783034801115219278511306481314205600320579501) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b0becc86f7a5c350
  have hBridge46 : q11EdgeS002G012082P00AtanPositive.hi = N3.frac (1043064920903091423214988820526942464697299088743601742834367560883997244093733112987156444431244462443636695142207274995911158797241170338199256526104431904901044307) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_dbc8ce1562a41340
  have hInt47 : (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt48 : (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt49 : (1043064920902456756545235754198026528943948168225245011757484863162443649275185199113446952782612590009049803690951946821783034801115219278511306481314205600320579501 : Int) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) = (1043064920902456756545235754198026528943948168225245011757484863162443649275185199113446952782612590009049803690951946821783034801115219278511306481314205600320579501 : Int) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G012082P00AtanShifted.hi) = q11EdgeS002G012082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt52 : (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt53 : (1043064920903091423214988820526942464697299088743601742834367560883997244093733112987156444431244462443636695142207274995911158797241170338199256526104431904901044307 : Int) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) = (1043064920903091423214988820526942464697299088743601742834367560883997244093733112987156444431244462443636695142207274995911158797241170338199256526104431904901044307 : Int) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G012082P00AtanShifted.lo) = q11EdgeS002G012082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G012082P00AtanValue_exact : atanI q11EdgeS002G012082P00AtanArgument = q11EdgeS002G012082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G012082P00AtanArgument q11EdgeS002G012082P00AtanMagnitude q11EdgeS002G012082P00AtanPositive q11EdgeS002G012082P00AtanValue
    q11EdgeS002G012082P00AtanMagnitude_exact q11EdgeS002G012082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G012082P00AtanArgument = N3.frac (2692973557333479260751) (203426098675000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (203426098675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 203426098674999999999 rfl
  have hInt7 : (0 : Int) * 203426098675000000000 ≤ (2692973557333479260751 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2692973557333479260751 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G012082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G012082P00AtanPositive.lo = N3.frac (1043064920902456756545235754198026528943948168225245011757484863162443649275185199113446952782612590009049803690951946821783034801115219278511306481314205600320579501) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b0becc86f7a5c350
  have hBridge10 : q11EdgeS002G012082P00AtanPositive.hi = N3.frac (1043064920903091423214988820526942464697299088743601742834367560883997244093733112987156444431244462443636695142207274995911158797241170338199256526104431904901044307) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_dbc8ce1562a41340
  have hInt11 : 0 < ((13637542724609375 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt12 : (1644209618057 : Int) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) ≤ (1043064920902456756545235754198026528943948168225245011757484863162443649275185199113446952782612590009049803690951946821783034801115219278511306481314205600320579501 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 220075026962652309998945733253276064430890885163125675402856833365494276247543563867256124032181455177591161398277966399564310614824727443799488920815634576127819776 rfl
  have hInt13 : (1043064920902456756545235754198026528943948168225245011757484863162443649275185199113446952782612590009049803690951946821783034801115219278511306481314205600320579501 : Int) * 1099511627776 < ((1644209618057 : Int)+1) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 477440664748577204200379897778634532009811512338578816117236049800799721644997816878374770871067532128432668524161325903637346451016248804324722279184365423872180223 rfl
  have hBridge14 : (rdn q11EdgeS002G012082P00AtanPositive.lo) = N3.frac (1644209618057) 1099511627776 := root129_rdn_cert (1644209618057 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((13637542724609375 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt16 : ((1644209618059 : Int)-1) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) < (1043064920903091423214988820526942464697299088743601742834367560883997244093733112987156444431244462443636695142207274995911158797241170338199256526104431904901044307 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 220382718406789779073277239854472933676595562651001559518323388765176418286379037050333133076349569553132170804526258657973021102593839555549110325495658191867871231 rfl
  have hInt17 : (1043064920903091423214988820526942464697299088743601742834367560883997244093733112987156444431244462443636695142207274995911158797241170338199256526104431904901044307 : Int) * 1099511627776 ≤ (1644209618059 : Int) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 477132973304439735126048391177437662764106834850702932001769494401117579606162343695297761826899417752891659117913033645228635963247136692575100874504341808132128768 rfl
  have hBridge18 : (rup q11EdgeS002G012082P00AtanPositive.hi) = N3.frac (1644209618059) 1099511627776 := root129_rup_cert (1644209618059 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G012082P00AtanValue.lo = N3.frac (1644209618057) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G012082P00AtanValue.hi = N3.frac (1644209618059) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1644209618057 : Int) * 1099511627776 = (1644209618057 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G012082P00AtanPositive.lo) = q11EdgeS002G012082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1644209618059 : Int) * 1099511627776 = (1644209618059 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G012082P00AtanPositive.hi) = q11EdgeS002G012082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G012082P00 : EV := ⟨⟨((-286896789003 : Rat) / 1099511627776), ((-35862098625 : Rat) / 137438953472)⟩, ⟨((1682934044423 : Rat) / 2199023255552), ((1682934044425 : Rat) / 2199023255552)⟩, ⟨((1644209618057 : Rat) / 1099511627776), ((1644209618059 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G012082P00AtU_exact : edge q11EdgeS002G012082P00U q11EdgeS002G012082Y = q11EdgeS002G012082P00 := by
  refine q11Edge082_exact q11EdgeS002G012082P00U q11EdgeS002G012082Y q11EdgeS002G012082P00LogArgument q11EdgeS002G012082P00AtanArgument q11EdgeS002G012082P00LogValue q11EdgeS002G012082P00AtanValue q11EdgeS002G012082P00
    q11EdgeS002G012082P00LogArgument_exact q11EdgeS002G012082P00AtanArgument_exact q11EdgeS002G012082P00LogValue_exact q11EdgeS002G012082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G012082P00U = N3.frac (2692973557333479260751) (1256312950191206245000) := rfl
  have hBridge5 : q11EdgeS002G012082Y = N3.frac (40685219735000000) (251262590038241249) := rfl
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
  have hInt17 : 0 < (1256312950191206245000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1256312950191206244999 rfl
  have hInt18 : (0 : Int) * 1256312950191206245000 ≤ (2692973557333479260751 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2692973557333479260751 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G012082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (251262590038241249 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 251262590038241248 rfl
  have hInt22 : (0 : Int) * 251262590038241249 ≤ (40685219735000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40685219735000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G012082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G012082P00LogValue.lo = N3.frac (1682934044423) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G012082P00LogValue.hi = N3.frac (1682934044425) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1682934044423 : Int) * (2199023255552 : Int) = (1682934044423 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082P00LogValue.lo) = N3.frac (1682934044423) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1682934044425 : Int) * (2199023255552 : Int) = (1682934044425 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082P00LogValue.hi) = N3.frac (1682934044425) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G012082P00AtanValue.lo = N3.frac (1644209618057) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G012082P00AtanValue.hi = N3.frac (1644209618059) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1682934044423 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-516089211129 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082P00LogValue.lo) - (1 : Rat)) = N3.frac (-516089211129) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1256312950191206245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2762661393721603977761773322240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2692973557333479260751 : Int) * (-516089211129 : Int) * (2762661393721603977761773322240000 : Int) = (-1389814598795492164461865682097879 : Int) * 1256312950191206245000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G012082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082P00LogValue.lo) - (1 : Rat))) = N3.frac (-1389814598795492164461865682097879) (2762661393721603977761773322240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (251262590038241249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4316658427690006215252770816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (40685219735000000 : Int) * (1644209618057 : Int) * (4316658427690006215252770816 : Int) = (1045234837516397949295234375 : Int) * 251262590038241249 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G012082Y * q11EdgeS002G012082P00AtanValue.lo) = N3.frac (1045234837516397949295234375) (4316658427690006215252770816) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2762661393721603977761773322240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4316658427690006215252770816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2762661393721603977761773322240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1389814598795492164461865682097879 : Int) * 4316658427690006215252770816 + (1045234837516397949295234375 : Int) * 2762661393721603977761773322240000) * (2762661393721603977761773322240000 : Int) = (-720864302784997476912915682097879 : Int) * 2762661393721603977761773322240000 * 4316658427690006215252770816 := rfl
  have hBridge57 : ((q11EdgeS002G012082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G012082Y * q11EdgeS002G012082P00AtanValue.lo)) = N3.frac (-720864302784997476912915682097879) (2762661393721603977761773322240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1682934044425 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-516089211127 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082P00LogValue.hi) - (1 : Rat)) = N3.frac (-516089211127) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1256312950191206245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2762661393721603977761773322240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2692973557333479260751 : Int) * (-516089211127 : Int) * (2762661393721603977761773322240000 : Int) = (-1389814598790106217347198723576377 : Int) * 1256312950191206245000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G012082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082P00LogValue.hi) - (1 : Rat))) = N3.frac (-1389814598790106217347198723576377) (2762661393721603977761773322240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (251262590038241249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4316658427690006215252770816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (40685219735000000 : Int) * (1644209618059 : Int) * (4316658427690006215252770816 : Int) = (1045234837517669362411953125 : Int) * 251262590038241249 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G012082Y * q11EdgeS002G012082P00AtanValue.hi) = N3.frac (1045234837517669362411953125) (4316658427690006215252770816) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2762661393721603977761773322240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4316658427690006215252770816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2762661393721603977761773322240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1389814598790106217347198723576377 : Int) * 4316658427690006215252770816 + (1045234837517669362411953125 : Int) * 2762661393721603977761773322240000) * (2762661393721603977761773322240000 : Int) = (-720864302778797825403548723576377 : Int) * 2762661393721603977761773322240000 * 4316658427690006215252770816 := rfl
  have hBridge77 : ((q11EdgeS002G012082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G012082Y * q11EdgeS002G012082P00AtanValue.hi)) = N3.frac (-720864302778797825403548723576377) (2762661393721603977761773322240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2762661393721603977761773322240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-286896789003 : Int) * 2762661393721603977761773322240000 ≤ (-720864302784997476912915682097879 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 537019338072084008127325479632896 rfl
  have hInt80 : (-720864302784997476912915682097879 : Int) * 1099511627776 < ((-286896789003 : Int)+1) * 2762661393721603977761773322240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2225642055649519969634447842607103 rfl
  have hBridge81 : (rdn ((q11EdgeS002G012082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G012082Y * q11EdgeS002G012082P00AtanValue.lo))) = N3.frac (-286896789003) 1099511627776 := root129_rdn_cert (-286896789003 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2762661393721603977761773322240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-286896789000 : Int)-1) * 2762661393721603977761773322240000 < (-720864302778797825403548723576377 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1828285473336875927890717151592447 rfl
  have hInt84 : (-720864302778797825403548723576377 : Int) * 1099511627776 ≤ (-286896789000 : Int) * 2762661393721603977761773322240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 934375920384728049871056170647552 rfl
  have hBridge85 : (rup ((q11EdgeS002G012082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G012082Y * q11EdgeS002G012082P00AtanValue.hi))) = N3.frac (-286896789000) 1099511627776 := root129_rup_cert (-286896789000 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G012082P00.g.lo = N3.frac (-286896789003) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-286896789003 : Int) * 1099511627776 = (-286896789003 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G012082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G012082Y * q11EdgeS002G012082P00AtanValue.lo))) = q11EdgeS002G012082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G012082P00.g.hi = N3.frac (-35862098625) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-286896789000 : Int) * 137438953472 = (-35862098625 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G012082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G012082Y * q11EdgeS002G012082P00AtanValue.hi))) = q11EdgeS002G012082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G012082P00.l.lo = N3.frac (1682934044423) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1682934044423 : Int) * 2199023255552 = (1682934044423 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082P00LogValue.lo) = q11EdgeS002G012082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G012082P00.l.hi = N3.frac (1682934044425) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1682934044425 : Int) * 2199023255552 = (1682934044425 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082P00LogValue.hi) = q11EdgeS002G012082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G012082P00.a.lo = N3.frac (1644209618057) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1644209618057 : Int) * 1099511627776 = (1644209618057 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G012082P00AtanValue.lo = q11EdgeS002G012082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G012082P00.a.hi = N3.frac (1644209618059) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1644209618059 : Int) * 1099511627776 = (1644209618059 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G012082P00AtanValue.hi = q11EdgeS002G012082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G012082P00_exact : edge (q11EdgeS002G012082X - pinnedEdge 0) q11EdgeS002G012082Y = q11EdgeS002G012082P00 := by
  rw [q11EdgeS002G012082P00U_exact]
  exact q11EdgeS002G012082P00AtU_exact

end Li2Lean.P0.Q11Data
end
