/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G021.Coordinates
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
def q11EdgeS004G021082P03U : Rat := ((518630886400275874791 : Rat) / 361592638802533701250)
def q11EdgeS004G021082P03LogArgument : Rat := ((349430092310950541436385128091700309293681 : Rat) / 130749236436179600881843136642024251562500)
def q11EdgeS004G021082P03AtanArgument : Rat := ((518630886400275874791 : Rat) / 283640786881250000000)
theorem q11EdgeS004G021082P03U_exact : q11EdgeS004G021082X - pinnedEdge 3 = q11EdgeS004G021082P03U := by
  have hBridge1 : q11EdgeS004G021082X = N3.frac (2978505142607437752289) (1446370555210134805000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1446370555210134805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (361592638802533701250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((2978505142607437752289 : Int) * 32 - (20 : Int) * 1446370555210134805000) * (361592638802533701250 : Int) = (518630886400275874791 : Int) * 1446370555210134805000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G021082X - pinnedEdge 3) = N3.frac (518630886400275874791) (361592638802533701250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G021082P03U = N3.frac (518630886400275874791) (361592638802533701250) := rfl
  have hInt9 : (361592638802533701250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (361592638802533701250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (518630886400275874791 : Int) * 361592638802533701250 = (518630886400275874791 : Int) * 361592638802533701250 := rfl
  have hBridge12 : (q11EdgeS004G021082X - pinnedEdge 3) = q11EdgeS004G021082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G021082P03LogArgument_exact : q11EdgeS004G021082P03U ^ 2 + q11EdgeS004G021082Y ^ 2 = q11EdgeS004G021082P03LogArgument := by
  have hBridge1 : q11EdgeS004G021082P03U = N3.frac (518630886400275874791) (361592638802533701250) := rfl
  have hInt2 : (361592638802533701250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (361592638802533701250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (130749236436179600881843136642024251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (518630886400275874791 : Int) * (518630886400275874791 : Int) * (130749236436179600881843136642024251562500 : Int) = (268977996328335859334783565591700309293681 : Int) * 361592638802533701250 * 361592638802533701250 := rfl
  have hBridge6 : (q11EdgeS004G021082P03U * q11EdgeS004G021082P03U) = N3.frac (268977996328335859334783565591700309293681) (130749236436179600881843136642024251562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P03U ^ 2) = (q11EdgeS004G021082P03U * q11EdgeS004G021082P03U) := pow_two q11EdgeS004G021082P03U
  have hBridge8 : (q11EdgeS004G021082P03U ^ 2) = N3.frac (268977996328335859334783565591700309293681) (130749236436179600881843136642024251562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082Y = N3.frac (226912629505000000) (289274111042026961) := rfl
  have hInt10 : (289274111042026961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (289274111042026961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (83679511319154944564379607450895521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (226912629505000000 : Int) * (226912629505000000 : Int) * (83679511319154944564379607450895521 : Int) = (51489341428873396545025000000000000 : Int) * 289274111042026961 * 289274111042026961 := rfl
  have hBridge14 : (q11EdgeS004G021082Y * q11EdgeS004G021082Y) = N3.frac (51489341428873396545025000000000000) (83679511319154944564379607450895521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G021082Y ^ 2) = (q11EdgeS004G021082Y * q11EdgeS004G021082Y) := pow_two q11EdgeS004G021082Y
  have hBridge16 : (q11EdgeS004G021082Y ^ 2) = N3.frac (51489341428873396545025000000000000) (83679511319154944564379607450895521) := hBridge15.trans hBridge14
  have hInt17 : (130749236436179600881843136642024251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (83679511319154944564379607450895521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (130749236436179600881843136642024251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((268977996328335859334783565591700309293681 : Int) * 83679511319154944564379607450895521 + (51489341428873396545025000000000000 : Int) * 130749236436179600881843136642024251562500) * (130749236436179600881843136642024251562500 : Int) = (349430092310950541436385128091700309293681 : Int) * 130749236436179600881843136642024251562500 * 83679511319154944564379607450895521 := rfl
  have hBridge21 : ((q11EdgeS004G021082P03U ^ 2) + (q11EdgeS004G021082Y ^ 2)) = N3.frac (349430092310950541436385128091700309293681) (130749236436179600881843136642024251562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G021082P03LogArgument = N3.frac (349430092310950541436385128091700309293681) (130749236436179600881843136642024251562500) := rfl
  have hInt23 : (130749236436179600881843136642024251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (130749236436179600881843136642024251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (349430092310950541436385128091700309293681 : Int) * 130749236436179600881843136642024251562500 = (349430092310950541436385128091700309293681 : Int) * 130749236436179600881843136642024251562500 := rfl
  have hBridge26 : ((q11EdgeS004G021082P03U ^ 2) + (q11EdgeS004G021082Y ^ 2)) = q11EdgeS004G021082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G021082P03AtanArgument_exact : q11EdgeS004G021082P03U / q11EdgeS004G021082Y = q11EdgeS004G021082P03AtanArgument := by
  have hBridge1 : q11EdgeS004G021082P03U = N3.frac (518630886400275874791) (361592638802533701250) := rfl
  have hBridge2 : q11EdgeS004G021082Y = N3.frac (226912629505000000) (289274111042026961) := rfl
  have hInt3 : (361592638802533701250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (289274111042026961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (283640786881250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (226912629505000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (518630886400275874791 : Int) * 289274111042026961 * (283640786881250000000 : Int) = (518630886400275874791 : Int) * 361592638802533701250 * (226912629505000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G021082P03U / q11EdgeS004G021082Y) = N3.frac (518630886400275874791) (283640786881250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G021082P03AtanArgument = N3.frac (518630886400275874791) (283640786881250000000) := rfl
  have hInt10 : (283640786881250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (283640786881250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (518630886400275874791 : Int) * 283640786881250000000 = (518630886400275874791 : Int) * 283640786881250000000 := rfl
  have hBridge13 : (q11EdgeS004G021082P03U / q11EdgeS004G021082Y) = q11EdgeS004G021082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G021082P03LogK : Int := 2
def q11EdgeS004G021082P03LogDown : Rat := ((734617004395 : Rat) / 1099511627776)
def q11EdgeS004G021082P03LogUp : Rat := ((183654251099 : Rat) / 274877906944)
def q11EdgeS004G021082P03LogY : Rat := ((-364894623381 : Rat) / 1834128632171)
theorem q11EdgeS004G021082P03LogK_exact : logRed q11EdgeS004G021082P03LogArgument = q11EdgeS004G021082P03LogK := by
  have hBridge1 : q11EdgeS004G021082P03LogArgument = N3.frac (349430092310950541436385128091700309293681) (130749236436179600881843136642024251562500) := rfl
  have hInt2 : (130749236436179600881843136642024251562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-29624966972604568993902479071588317923279 : Int) * 349430092310950541436385128091700309293681 + (79173349123143447831041814034155072219672 : Int) * 130749236436179600881843136642024251562500 = 1 := rfl
  have hBridge4 : q11EdgeS004G021082P03LogArgument.num = (349430092310950541436385128091700309293681 : Int) ∧ q11EdgeS004G021082P03LogArgument.den = (130749236436179600881843136642024251562500 : Nat) := N3.canonical hInt2 (-29624966972604568993902479071588317923279) (79173349123143447831041814034155072219672) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 349430092310950541436385128091700309293681 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (349430092310950541436385128091700309293681 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 349430092310950541436385128091700309293681 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 130749236436179600881843136642024251562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (130749236436179600881843136642024251562500 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 130749236436179600881843136642024251562500 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (130749236436179600881843136642024251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (522996945744718403527372546568097006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (349430092310950541436385128091700309293681 : Int) * 1 * (522996945744718403527372546568097006250000 : Int) = (349430092310950541436385128091700309293681 : Int) * 130749236436179600881843136642024251562500 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G021082P03LogArgument / pow2z (2 : Int)) = N3.frac (349430092310950541436385128091700309293681) (522996945744718403527372546568097006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (522996945744718403527372546568097006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 522996945744718403527372546568097006249999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (349430092310950541436385128091700309293681 : Int) * 3 ≤ (4 : Int) * 522996945744718403527372546568097006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1043697506046021989800334801997287097118957 rfl
  have hBridge42 : (q11EdgeS004G021082P03LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (522996945744718403527372546568097006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 522996945744718403527372546568097006249999 rfl
  have hInt45 : (2 : Int) * 522996945744718403527372546568097006250000 ≤ (349430092310950541436385128091700309293681 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2296385443414817254410291138906915381043 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G021082P03LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (138 : Int) - 136 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G021082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G021082P03LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 349430092310950541436385128091700309293681 : Int) - (Nat.log2 130749236436179600881843136642024251562500 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G021082P03LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G021082P03LogDown_exact : rdn (q11EdgeS004G021082P03LogArgument / pow2z q11EdgeS004G021082P03LogK) = q11EdgeS004G021082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G021082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G021082P03LogK]
  have hBridge8 : pow2z q11EdgeS004G021082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082P03LogArgument = N3.frac (349430092310950541436385128091700309293681) (130749236436179600881843136642024251562500) := rfl
  have hInt10 : (130749236436179600881843136642024251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (522996945744718403527372546568097006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (349430092310950541436385128091700309293681 : Int) * 1 * (522996945744718403527372546568097006250000 : Int) = (349430092310950541436385128091700309293681 : Int) * 130749236436179600881843136642024251562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G021082P03LogArgument / pow2z q11EdgeS004G021082P03LogK) = N3.frac (349430092310950541436385128091700309293681) (522996945744718403527372546568097006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (522996945744718403527372546568097006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (734617004395 : Int) * 522996945744718403527372546568097006250000 ≤ (349430092310950541436385128091700309293681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11795372443127796325611059915264672133456 rfl
  have hInt18 : (349430092310950541436385128091700309293681 : Int) * 1099511627776 < ((734617004395 : Int)+1) * 522996945744718403527372546568097006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 511201573301590607201761486652832334116543 rfl
  have hBridge19 : (rdn (q11EdgeS004G021082P03LogArgument / pow2z q11EdgeS004G021082P03LogK)) = N3.frac (734617004395) 1099511627776 := root129_rdn_cert (734617004395 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G021082P03LogDown = N3.frac (734617004395) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (734617004395 : Int) * 1099511627776 = (734617004395 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G021082P03LogArgument / pow2z q11EdgeS004G021082P03LogK)) = q11EdgeS004G021082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G021082P03LogUp_exact : rup (q11EdgeS004G021082P03LogArgument / pow2z q11EdgeS004G021082P03LogK) = q11EdgeS004G021082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G021082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G021082P03LogK]
  have hBridge8 : pow2z q11EdgeS004G021082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082P03LogArgument = N3.frac (349430092310950541436385128091700309293681) (130749236436179600881843136642024251562500) := rfl
  have hInt10 : (130749236436179600881843136642024251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (522996945744718403527372546568097006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (349430092310950541436385128091700309293681 : Int) * 1 * (522996945744718403527372546568097006250000 : Int) = (349430092310950541436385128091700309293681 : Int) * 130749236436179600881843136642024251562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G021082P03LogArgument / pow2z q11EdgeS004G021082P03LogK) = N3.frac (349430092310950541436385128091700309293681) (522996945744718403527372546568097006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (522996945744718403527372546568097006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((734617004396 : Int)-1) * 522996945744718403527372546568097006250000 < (349430092310950541436385128091700309293681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11795372443127796325611059915264672133455 rfl
  have hInt18 : (349430092310950541436385128091700309293681 : Int) * 1099511627776 ≤ (734617004396 : Int) * 522996945744718403527372546568097006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 511201573301590607201761486652832334116544 rfl
  have hBridge19 : (rup (q11EdgeS004G021082P03LogArgument / pow2z q11EdgeS004G021082P03LogK)) = N3.frac (734617004396) 1099511627776 := root129_rup_cert (734617004396 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G021082P03LogUp = N3.frac (183654251099) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (734617004396 : Int) * 274877906944 = (183654251099 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G021082P03LogArgument / pow2z q11EdgeS004G021082P03LogK)) = q11EdgeS004G021082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G021082P03LogY_exact : logCoordinate q11EdgeS004G021082P03LogDown = q11EdgeS004G021082P03LogY := by
  have hBridge1 : q11EdgeS004G021082P03LogDown = N3.frac (734617004395) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((734617004395 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-364894623381 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G021082P03LogDown - (1 : Rat)) = N3.frac (-364894623381) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((734617004395 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1834128632171 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G021082P03LogDown + (1 : Rat)) = N3.frac (1834128632171) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1834128632171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1834128632171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-364894623381 : Int) * 1099511627776 * (1834128632171 : Int) = (-364894623381 : Int) * 1099511627776 * (1834128632171 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G021082P03LogDown - (1 : Rat)) / (q11EdgeS004G021082P03LogDown + (1 : Rat))) = N3.frac (-364894623381) (1834128632171) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G021082P03LogDown = ((q11EdgeS004G021082P03LogDown - (1 : Rat)) / (q11EdgeS004G021082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G021082P03LogDown = N3.frac (-364894623381) (1834128632171) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G021082P03LogY = N3.frac (-364894623381) (1834128632171) := rfl
  have hInt23 : (1834128632171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1834128632171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-364894623381 : Int) * 1834128632171 = (-364894623381 : Int) * 1834128632171 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G021082P03LogDown = q11EdgeS004G021082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G021082P03LogH0 : Rat := ((168108296642340717613331975785809671353302598404146075931042767597875115383172148189685595988334404501607476113891359441115692 : Rat) / 165866482766168171021105751130942987243864040225745291355492518460812105847879147500409564978267954955462689080741697483647385)
def q11EdgeS004G021082P03LogH1 : Rat := ((50510989844881983789006210990951760672913201770371039249196685931680742419332518862221144016270268161 : Rat) / 147917755756364496846846407045628627361622661734774187866307966710157944417933904881862931700804417955)
def q11EdgeS004G021082P03LogH2 : Rat := ((3016869647597167286843362910335016696578887842572251685075175141946824235872 : Rat) / 14656810508140629335589590237225878610058911923280597301421838446546519060585)
def q11EdgeS004G021082P03LogH3 : Rat := ((128439767220312655353456502989909195757052395613191 : Rat) / 871384614401702881677102738213601977628604382194237)
def q11EdgeS004G021082P03LogH4 : Rat := ((38202639008395354064746100 : Rat) / 333038756095596878201150859)
def q11EdgeS004G021082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G021082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G021082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G021082P03LogP1 : Rat := ((133148086172361831871161 : Rat) / 3364027839349463416173241)
def q11EdgeS004G021082P03LogP2 : Rat := ((17728412851362692055906372581674371870503487921 : Rat) / 11316683303918219242559775820955869839332524444081)
def q11EdgeS004G021082P03LogP3 : Rat := ((2360504242032446654280444820303972206670822499004172749029632391746281 : Rat) / 38069637683482154118414520096690593792360810190339213769926853107913036521)
def q11EdgeS004G021082P03LogP4 : Rat := ((314296622228361857210903837786917554027081664003864619286569200962644561283867864626592902241 : Rat) / 128067321001181382551382170602275867845560746090713582568232005809660557937605112451829378095934561)
def q11EdgeS004G021082P03LogP5 : Rat := ((41847993740144177761235853887896430694095811416247773139144760966347167621691999716835524196289557463830062580171801 : Rat) / 430822033158878366288586366573877888945101403183754003520759788209901573630854928572492376566929753131071919690238175282201)
def q11EdgeS004G021082P03LogP6 : Rat := ((5571980276653175494136447697322902954772794032323037700273707096722070850236878144951905305268719519731410686819369883233543062332677330961 : Rat) / 1449297313351604473680046589568570149126008037157360652553266203932850338971312964502306529243185064520188129719186044348694170220420277182679783441)
theorem q11EdgeS004G021082P03LogH6_exact : hsum (q11EdgeS004G021082P03LogY ^ 2) 6 0 = q11EdgeS004G021082P03LogH6 := by
  have hBridge1 : q11EdgeS004G021082P03LogY = N3.frac (-364894623381) (1834128632171) := rfl
  have hInt2 : (1834128632171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834128632171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3364027839349463416173241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364894623381 : Int) * (-364894623381 : Int) * (3364027839349463416173241 : Int) = (133148086172361831871161 : Int) * 1834128632171 * 1834128632171 := rfl
  have hBridge6 : (q11EdgeS004G021082P03LogY * q11EdgeS004G021082P03LogY) = N3.frac (133148086172361831871161) (3364027839349463416173241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P03LogY ^ 2) = (q11EdgeS004G021082P03LogY * q11EdgeS004G021082P03LogY) := pow_two q11EdgeS004G021082P03LogY
  have hBridge8 : (q11EdgeS004G021082P03LogY ^ 2) = N3.frac (133148086172361831871161) (3364027839349463416173241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G021082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G021082P03LogH5_exact : hsum (q11EdgeS004G021082P03LogY ^ 2) 5 1 = q11EdgeS004G021082P03LogH5 := by
  have hBridge1 : q11EdgeS004G021082P03LogY = N3.frac (-364894623381) (1834128632171) := rfl
  have hInt2 : (1834128632171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834128632171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3364027839349463416173241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364894623381 : Int) * (-364894623381 : Int) * (3364027839349463416173241 : Int) = (133148086172361831871161 : Int) * 1834128632171 * 1834128632171 := rfl
  have hBridge6 : (q11EdgeS004G021082P03LogY * q11EdgeS004G021082P03LogY) = N3.frac (133148086172361831871161) (3364027839349463416173241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P03LogY ^ 2) = (q11EdgeS004G021082P03LogY * q11EdgeS004G021082P03LogY) := pow_two q11EdgeS004G021082P03LogY
  have hBridge8 : (q11EdgeS004G021082P03LogY ^ 2) = N3.frac (133148086172361831871161) (3364027839349463416173241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G021082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3364027839349463416173241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133148086172361831871161 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3364027839349463416173241 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G021082P03LogY ^ 2) * q11EdgeS004G021082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G021082P03LogY ^ 2) * q11EdgeS004G021082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G021082P03LogY ^ 2) * q11EdgeS004G021082P03LogH6)) = q11EdgeS004G021082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G021082P03LogY ^ 2) 5 0 q11EdgeS004G021082P03LogH6 q11EdgeS004G021082P03LogH5 q11EdgeS004G021082P03LogH6_exact hBridge32
theorem q11EdgeS004G021082P03LogH4_exact : hsum (q11EdgeS004G021082P03LogY ^ 2) 4 2 = q11EdgeS004G021082P03LogH4 := by
  have hBridge1 : q11EdgeS004G021082P03LogY = N3.frac (-364894623381) (1834128632171) := rfl
  have hInt2 : (1834128632171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834128632171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3364027839349463416173241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364894623381 : Int) * (-364894623381 : Int) * (3364027839349463416173241 : Int) = (133148086172361831871161 : Int) * 1834128632171 * 1834128632171 := rfl
  have hBridge6 : (q11EdgeS004G021082P03LogY * q11EdgeS004G021082P03LogY) = N3.frac (133148086172361831871161) (3364027839349463416173241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P03LogY ^ 2) = (q11EdgeS004G021082P03LogY * q11EdgeS004G021082P03LogY) := pow_two q11EdgeS004G021082P03LogY
  have hBridge8 : (q11EdgeS004G021082P03LogY ^ 2) = N3.frac (133148086172361831871161) (3364027839349463416173241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082P03LogH4 = N3.frac (38202639008395354064746100) (333038756095596878201150859) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G021082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3364027839349463416173241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37004306232844097577905651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133148086172361831871161 : Int) * (1 : Int) * (37004306232844097577905651 : Int) = (133148086172361831871161 : Int) * 3364027839349463416173241 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G021082P03LogY ^ 2) * q11EdgeS004G021082P03LogH5) = N3.frac (133148086172361831871161) (37004306232844097577905651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37004306232844097577905651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (333038756095596878201150859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37004306232844097577905651 + (133148086172361831871161 : Int) * 9) * (333038756095596878201150859 : Int) = (38202639008395354064746100 : Int) * 9 * 37004306232844097577905651 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G021082P03LogY ^ 2) * q11EdgeS004G021082P03LogH5)) = N3.frac (38202639008395354064746100) (333038756095596878201150859) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (333038756095596878201150859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (333038756095596878201150859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38202639008395354064746100 : Int) * 333038756095596878201150859 = (38202639008395354064746100 : Int) * 333038756095596878201150859 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G021082P03LogY ^ 2) * q11EdgeS004G021082P03LogH5)) = q11EdgeS004G021082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G021082P03LogY ^ 2) 4 1 q11EdgeS004G021082P03LogH5 q11EdgeS004G021082P03LogH4 q11EdgeS004G021082P03LogH5_exact hBridge32
theorem q11EdgeS004G021082P03LogH3_exact : hsum (q11EdgeS004G021082P03LogY ^ 2) 3 3 = q11EdgeS004G021082P03LogH3 := by
  have hBridge1 : q11EdgeS004G021082P03LogY = N3.frac (-364894623381) (1834128632171) := rfl
  have hInt2 : (1834128632171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834128632171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3364027839349463416173241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364894623381 : Int) * (-364894623381 : Int) * (3364027839349463416173241 : Int) = (133148086172361831871161 : Int) * 1834128632171 * 1834128632171 := rfl
  have hBridge6 : (q11EdgeS004G021082P03LogY * q11EdgeS004G021082P03LogY) = N3.frac (133148086172361831871161) (3364027839349463416173241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P03LogY ^ 2) = (q11EdgeS004G021082P03LogY * q11EdgeS004G021082P03LogY) := pow_two q11EdgeS004G021082P03LogY
  have hBridge8 : (q11EdgeS004G021082P03LogY ^ 2) = N3.frac (133148086172361831871161) (3364027839349463416173241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082P03LogH3 = N3.frac (128439767220312655353456502989909195757052395613191) (871384614401702881677102738213601977628604382194237) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G021082P03LogH4 = N3.frac (38202639008395354064746100) (333038756095596878201150859) := rfl
  have hInt19 : (3364027839349463416173241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (333038756095596878201150859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (124483516343100411668157534030514568232657768884891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133148086172361831871161 : Int) * (38202639008395354064746100 : Int) * (124483516343100411668157534030514568232657768884891 : Int) = (565178696744606240756995565627803932056375246900 : Int) * 3364027839349463416173241 * 333038756095596878201150859 := rfl
  have hBridge23 : ((q11EdgeS004G021082P03LogY ^ 2) * q11EdgeS004G021082P03LogH4) = N3.frac (565178696744606240756995565627803932056375246900) (124483516343100411668157534030514568232657768884891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (124483516343100411668157534030514568232657768884891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (871384614401702881677102738213601977628604382194237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 124483516343100411668157534030514568232657768884891 + (565178696744606240756995565627803932056375246900 : Int) * 7) * (871384614401702881677102738213601977628604382194237 : Int) = (128439767220312655353456502989909195757052395613191 : Int) * 7 * 124483516343100411668157534030514568232657768884891 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G021082P03LogY ^ 2) * q11EdgeS004G021082P03LogH4)) = N3.frac (128439767220312655353456502989909195757052395613191) (871384614401702881677102738213601977628604382194237) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (871384614401702881677102738213601977628604382194237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (871384614401702881677102738213601977628604382194237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (128439767220312655353456502989909195757052395613191 : Int) * 871384614401702881677102738213601977628604382194237 = (128439767220312655353456502989909195757052395613191 : Int) * 871384614401702881677102738213601977628604382194237 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G021082P03LogY ^ 2) * q11EdgeS004G021082P03LogH4)) = q11EdgeS004G021082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G021082P03LogY ^ 2) 3 2 q11EdgeS004G021082P03LogH4 q11EdgeS004G021082P03LogH3 q11EdgeS004G021082P03LogH4_exact hBridge32
theorem q11EdgeS004G021082P03LogH2_exact : hsum (q11EdgeS004G021082P03LogY ^ 2) 2 4 = q11EdgeS004G021082P03LogH2 := by
  have hBridge1 : q11EdgeS004G021082P03LogY = N3.frac (-364894623381) (1834128632171) := rfl
  have hInt2 : (1834128632171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834128632171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3364027839349463416173241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364894623381 : Int) * (-364894623381 : Int) * (3364027839349463416173241 : Int) = (133148086172361831871161 : Int) * 1834128632171 * 1834128632171 := rfl
  have hBridge6 : (q11EdgeS004G021082P03LogY * q11EdgeS004G021082P03LogY) = N3.frac (133148086172361831871161) (3364027839349463416173241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P03LogY ^ 2) = (q11EdgeS004G021082P03LogY * q11EdgeS004G021082P03LogY) := pow_two q11EdgeS004G021082P03LogY
  have hBridge8 : (q11EdgeS004G021082P03LogY ^ 2) = N3.frac (133148086172361831871161) (3364027839349463416173241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082P03LogH2 = N3.frac (3016869647597167286843362910335016696578887842572251685075175141946824235872) (14656810508140629335589590237225878610058911923280597301421838446546519060585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G021082P03LogH3 = N3.frac (128439767220312655353456502989909195757052395613191) (871384614401702881677102738213601977628604382194237) := rfl
  have hInt19 : (3364027839349463416173241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (871384614401702881677102738213601977628604382194237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2931362101628125867117918047445175722011782384656119460284367689309303812117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133148086172361831871161 : Int) * (128439767220312655353456502989909195757052395613191 : Int) * (2931362101628125867117918047445175722011782384656119460284367689309303812117 : Int) = (17101509193808283945088972577968194913421091583226444958161490527504084751 : Int) * 3364027839349463416173241 * 871384614401702881677102738213601977628604382194237 := rfl
  have hBridge23 : ((q11EdgeS004G021082P03LogY ^ 2) * q11EdgeS004G021082P03LogH3) = N3.frac (17101509193808283945088972577968194913421091583226444958161490527504084751) (2931362101628125867117918047445175722011782384656119460284367689309303812117) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2931362101628125867117918047445175722011782384656119460284367689309303812117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14656810508140629335589590237225878610058911923280597301421838446546519060585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2931362101628125867117918047445175722011782384656119460284367689309303812117 + (17101509193808283945088972577968194913421091583226444958161490527504084751 : Int) * 5) * (14656810508140629335589590237225878610058911923280597301421838446546519060585 : Int) = (3016869647597167286843362910335016696578887842572251685075175141946824235872 : Int) * 5 * 2931362101628125867117918047445175722011782384656119460284367689309303812117 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G021082P03LogY ^ 2) * q11EdgeS004G021082P03LogH3)) = N3.frac (3016869647597167286843362910335016696578887842572251685075175141946824235872) (14656810508140629335589590237225878610058911923280597301421838446546519060585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14656810508140629335589590237225878610058911923280597301421838446546519060585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14656810508140629335589590237225878610058911923280597301421838446546519060585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3016869647597167286843362910335016696578887842572251685075175141946824235872 : Int) * 14656810508140629335589590237225878610058911923280597301421838446546519060585 = (3016869647597167286843362910335016696578887842572251685075175141946824235872 : Int) * 14656810508140629335589590237225878610058911923280597301421838446546519060585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G021082P03LogY ^ 2) * q11EdgeS004G021082P03LogH3)) = q11EdgeS004G021082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G021082P03LogY ^ 2) 2 3 q11EdgeS004G021082P03LogH3 q11EdgeS004G021082P03LogH2 q11EdgeS004G021082P03LogH3_exact hBridge32
theorem q11EdgeS004G021082P03LogH1_exact : hsum (q11EdgeS004G021082P03LogY ^ 2) 1 5 = q11EdgeS004G021082P03LogH1 := by
  have hBridge1 : q11EdgeS004G021082P03LogY = N3.frac (-364894623381) (1834128632171) := rfl
  have hInt2 : (1834128632171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834128632171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3364027839349463416173241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364894623381 : Int) * (-364894623381 : Int) * (3364027839349463416173241 : Int) = (133148086172361831871161 : Int) * 1834128632171 * 1834128632171 := rfl
  have hBridge6 : (q11EdgeS004G021082P03LogY * q11EdgeS004G021082P03LogY) = N3.frac (133148086172361831871161) (3364027839349463416173241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P03LogY ^ 2) = (q11EdgeS004G021082P03LogY * q11EdgeS004G021082P03LogY) := pow_two q11EdgeS004G021082P03LogY
  have hBridge8 : (q11EdgeS004G021082P03LogY ^ 2) = N3.frac (133148086172361831871161) (3364027839349463416173241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082P03LogH1 = N3.frac (50510989844881983789006210990951760672913201770371039249196685931680742419332518862221144016270268161) (147917755756364496846846407045628627361622661734774187866307966710157944417933904881862931700804417955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G021082P03LogH2 = N3.frac (3016869647597167286843362910335016696578887842572251685075175141946824235872) (14656810508140629335589590237225878610058911923280597301421838446546519060585) := rfl
  have hInt19 : (3364027839349463416173241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14656810508140629335589590237225878610058911923280597301421838446546519060585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (49305918585454832282282135681876209120540887244924729288769322236719314805977968293954310566934805985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133148086172361831871161 : Int) * (3016869647597167286843362910335016696578887842572251685075175141946824235872 : Int) * (49305918585454832282282135681876209120540887244924729288769322236719314805977968293954310566934805985 : Int) = (401690419809050502241358436358517184124104841815436653475787898320475871118183522755611149778487392 : Int) * 3364027839349463416173241 * 14656810508140629335589590237225878610058911923280597301421838446546519060585 := rfl
  have hBridge23 : ((q11EdgeS004G021082P03LogY ^ 2) * q11EdgeS004G021082P03LogH2) = N3.frac (401690419809050502241358436358517184124104841815436653475787898320475871118183522755611149778487392) (49305918585454832282282135681876209120540887244924729288769322236719314805977968293954310566934805985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49305918585454832282282135681876209120540887244924729288769322236719314805977968293954310566934805985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (147917755756364496846846407045628627361622661734774187866307966710157944417933904881862931700804417955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 49305918585454832282282135681876209120540887244924729288769322236719314805977968293954310566934805985 + (401690419809050502241358436358517184124104841815436653475787898320475871118183522755611149778487392 : Int) * 3) * (147917755756364496846846407045628627361622661734774187866307966710157944417933904881862931700804417955 : Int) = (50510989844881983789006210990951760672913201770371039249196685931680742419332518862221144016270268161 : Int) * 3 * 49305918585454832282282135681876209120540887244924729288769322236719314805977968293954310566934805985 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G021082P03LogY ^ 2) * q11EdgeS004G021082P03LogH2)) = N3.frac (50510989844881983789006210990951760672913201770371039249196685931680742419332518862221144016270268161) (147917755756364496846846407045628627361622661734774187866307966710157944417933904881862931700804417955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (147917755756364496846846407045628627361622661734774187866307966710157944417933904881862931700804417955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (147917755756364496846846407045628627361622661734774187866307966710157944417933904881862931700804417955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50510989844881983789006210990951760672913201770371039249196685931680742419332518862221144016270268161 : Int) * 147917755756364496846846407045628627361622661734774187866307966710157944417933904881862931700804417955 = (50510989844881983789006210990951760672913201770371039249196685931680742419332518862221144016270268161 : Int) * 147917755756364496846846407045628627361622661734774187866307966710157944417933904881862931700804417955 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G021082P03LogY ^ 2) * q11EdgeS004G021082P03LogH2)) = q11EdgeS004G021082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G021082P03LogY ^ 2) 1 4 q11EdgeS004G021082P03LogH2 q11EdgeS004G021082P03LogH1 q11EdgeS004G021082P03LogH2_exact hBridge32
theorem q11EdgeS004G021082P03LogH0_exact : hsum (q11EdgeS004G021082P03LogY ^ 2) 0 6 = q11EdgeS004G021082P03LogH0 := by
  have hBridge1 : q11EdgeS004G021082P03LogY = N3.frac (-364894623381) (1834128632171) := rfl
  have hInt2 : (1834128632171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834128632171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3364027839349463416173241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364894623381 : Int) * (-364894623381 : Int) * (3364027839349463416173241 : Int) = (133148086172361831871161 : Int) * 1834128632171 * 1834128632171 := rfl
  have hBridge6 : (q11EdgeS004G021082P03LogY * q11EdgeS004G021082P03LogY) = N3.frac (133148086172361831871161) (3364027839349463416173241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P03LogY ^ 2) = (q11EdgeS004G021082P03LogY * q11EdgeS004G021082P03LogY) := pow_two q11EdgeS004G021082P03LogY
  have hBridge8 : (q11EdgeS004G021082P03LogY ^ 2) = N3.frac (133148086172361831871161) (3364027839349463416173241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082P03LogH0 = N3.frac (168108296642340717613331975785809671353302598404146075931042767597875115383172148189685595988334404501607476113891359441115692) (165866482766168171021105751130942987243864040225745291355492518460812105847879147500409564978267954955462689080741697483647385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G021082P03LogH1 = N3.frac (50510989844881983789006210990951760672913201770371039249196685931680742419332518862221144016270268161) (147917755756364496846846407045628627361622661734774187866307966710157944417933904881862931700804417955) := rfl
  have hInt19 : (3364027839349463416173241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (147917755756364496846846407045628627361622661734774187866307966710157944417933904881862931700804417955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (165866482766168171021105751130942987243864040225745291355492518460812105847879147500409564978267954955462689080741697483647385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133148086172361831871161 : Int) * (50510989844881983789006210990951760672913201770371039249196685931680742419332518862221144016270268161 : Int) * (165866482766168171021105751130942987243864040225745291355492518460812105847879147500409564978267954955462689080741697483647385 : Int) = (2241813876172546592226224654866684109438558178400784575550249137063009535293000689276031010066449546144787033149661957468307 : Int) * 3364027839349463416173241 * 147917755756364496846846407045628627361622661734774187866307966710157944417933904881862931700804417955 := rfl
  have hBridge23 : ((q11EdgeS004G021082P03LogY ^ 2) * q11EdgeS004G021082P03LogH1) = N3.frac (2241813876172546592226224654866684109438558178400784575550249137063009535293000689276031010066449546144787033149661957468307) (165866482766168171021105751130942987243864040225745291355492518460812105847879147500409564978267954955462689080741697483647385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (165866482766168171021105751130942987243864040225745291355492518460812105847879147500409564978267954955462689080741697483647385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (165866482766168171021105751130942987243864040225745291355492518460812105847879147500409564978267954955462689080741697483647385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 165866482766168171021105751130942987243864040225745291355492518460812105847879147500409564978267954955462689080741697483647385 + (2241813876172546592226224654866684109438558178400784575550249137063009535293000689276031010066449546144787033149661957468307 : Int) * 1) * (165866482766168171021105751130942987243864040225745291355492518460812105847879147500409564978267954955462689080741697483647385 : Int) = (168108296642340717613331975785809671353302598404146075931042767597875115383172148189685595988334404501607476113891359441115692 : Int) * 1 * 165866482766168171021105751130942987243864040225745291355492518460812105847879147500409564978267954955462689080741697483647385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G021082P03LogY ^ 2) * q11EdgeS004G021082P03LogH1)) = N3.frac (168108296642340717613331975785809671353302598404146075931042767597875115383172148189685595988334404501607476113891359441115692) (165866482766168171021105751130942987243864040225745291355492518460812105847879147500409564978267954955462689080741697483647385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (165866482766168171021105751130942987243864040225745291355492518460812105847879147500409564978267954955462689080741697483647385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (165866482766168171021105751130942987243864040225745291355492518460812105847879147500409564978267954955462689080741697483647385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (168108296642340717613331975785809671353302598404146075931042767597875115383172148189685595988334404501607476113891359441115692 : Int) * 165866482766168171021105751130942987243864040225745291355492518460812105847879147500409564978267954955462689080741697483647385 = (168108296642340717613331975785809671353302598404146075931042767597875115383172148189685595988334404501607476113891359441115692 : Int) * 165866482766168171021105751130942987243864040225745291355492518460812105847879147500409564978267954955462689080741697483647385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G021082P03LogY ^ 2) * q11EdgeS004G021082P03LogH1)) = q11EdgeS004G021082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G021082P03LogY ^ 2) 0 5 q11EdgeS004G021082P03LogH1 q11EdgeS004G021082P03LogH0 q11EdgeS004G021082P03LogH1_exact hBridge32
theorem q11EdgeS004G021082P03LogP0_exact : (q11EdgeS004G021082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G021082P03LogP0 := by
  have hBridge1 : q11EdgeS004G021082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G021082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G021082P03LogP1_exact : (q11EdgeS004G021082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G021082P03LogP1 := by
  have hBridge1 : q11EdgeS004G021082P03LogP1 = N3.frac (133148086172361831871161) (3364027839349463416173241) := rfl
  have hBridge2 : q11EdgeS004G021082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G021082P03LogY = N3.frac (-364894623381) (1834128632171) := rfl
  have hInt4 : (1834128632171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834128632171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3364027839349463416173241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364894623381 : Int) * (-364894623381 : Int) * (3364027839349463416173241 : Int) = (133148086172361831871161 : Int) * 1834128632171 * 1834128632171 := rfl
  have hBridge8 : (q11EdgeS004G021082P03LogY * q11EdgeS004G021082P03LogY) = N3.frac (133148086172361831871161) (3364027839349463416173241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082P03LogY ^ 2) = (q11EdgeS004G021082P03LogY * q11EdgeS004G021082P03LogY) := pow_two q11EdgeS004G021082P03LogY
  have hBridge10 : (q11EdgeS004G021082P03LogY ^ 2) = N3.frac (133148086172361831871161) (3364027839349463416173241) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3364027839349463416173241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3364027839349463416173241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (133148086172361831871161 : Int) * (3364027839349463416173241 : Int) = (133148086172361831871161 : Int) * 1 * 3364027839349463416173241 := rfl
  have hBridge15 : (q11EdgeS004G021082P03LogP0 * (q11EdgeS004G021082P03LogY ^ 2)) = N3.frac (133148086172361831871161) (3364027839349463416173241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3364027839349463416173241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3364027839349463416173241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (133148086172361831871161 : Int) * 3364027839349463416173241 = (133148086172361831871161 : Int) * 3364027839349463416173241 := rfl
  have hBridge19 : (q11EdgeS004G021082P03LogP0 * (q11EdgeS004G021082P03LogY ^ 2)) = q11EdgeS004G021082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082P03LogY ^ 2) 0 q11EdgeS004G021082P03LogP0 q11EdgeS004G021082P03LogP1 q11EdgeS004G021082P03LogP0_exact hBridge19
theorem q11EdgeS004G021082P03LogP2_exact : (q11EdgeS004G021082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G021082P03LogP2 := by
  have hBridge1 : q11EdgeS004G021082P03LogP2 = N3.frac (17728412851362692055906372581674371870503487921) (11316683303918219242559775820955869839332524444081) := rfl
  have hBridge2 : q11EdgeS004G021082P03LogP1 = N3.frac (133148086172361831871161) (3364027839349463416173241) := rfl
  have hBridge3 : q11EdgeS004G021082P03LogY = N3.frac (-364894623381) (1834128632171) := rfl
  have hInt4 : (1834128632171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834128632171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3364027839349463416173241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364894623381 : Int) * (-364894623381 : Int) * (3364027839349463416173241 : Int) = (133148086172361831871161 : Int) * 1834128632171 * 1834128632171 := rfl
  have hBridge8 : (q11EdgeS004G021082P03LogY * q11EdgeS004G021082P03LogY) = N3.frac (133148086172361831871161) (3364027839349463416173241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082P03LogY ^ 2) = (q11EdgeS004G021082P03LogY * q11EdgeS004G021082P03LogY) := pow_two q11EdgeS004G021082P03LogY
  have hBridge10 : (q11EdgeS004G021082P03LogY ^ 2) = N3.frac (133148086172361831871161) (3364027839349463416173241) := hBridge9.trans hBridge8
  have hInt11 : (3364027839349463416173241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3364027839349463416173241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11316683303918219242559775820955869839332524444081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (133148086172361831871161 : Int) * (133148086172361831871161 : Int) * (11316683303918219242559775820955869839332524444081 : Int) = (17728412851362692055906372581674371870503487921 : Int) * 3364027839349463416173241 * 3364027839349463416173241 := rfl
  have hBridge15 : (q11EdgeS004G021082P03LogP1 * (q11EdgeS004G021082P03LogY ^ 2)) = N3.frac (17728412851362692055906372581674371870503487921) (11316683303918219242559775820955869839332524444081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11316683303918219242559775820955869839332524444081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11316683303918219242559775820955869839332524444081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17728412851362692055906372581674371870503487921 : Int) * 11316683303918219242559775820955869839332524444081 = (17728412851362692055906372581674371870503487921 : Int) * 11316683303918219242559775820955869839332524444081 := rfl
  have hBridge19 : (q11EdgeS004G021082P03LogP1 * (q11EdgeS004G021082P03LogY ^ 2)) = q11EdgeS004G021082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082P03LogY ^ 2) 1 q11EdgeS004G021082P03LogP1 q11EdgeS004G021082P03LogP2 q11EdgeS004G021082P03LogP1_exact hBridge19
theorem q11EdgeS004G021082P03LogP3_exact : (q11EdgeS004G021082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G021082P03LogP3 := by
  have hBridge1 : q11EdgeS004G021082P03LogP3 = N3.frac (2360504242032446654280444820303972206670822499004172749029632391746281) (38069637683482154118414520096690593792360810190339213769926853107913036521) := rfl
  have hBridge2 : q11EdgeS004G021082P03LogP2 = N3.frac (17728412851362692055906372581674371870503487921) (11316683303918219242559775820955869839332524444081) := rfl
  have hBridge3 : q11EdgeS004G021082P03LogY = N3.frac (-364894623381) (1834128632171) := rfl
  have hInt4 : (1834128632171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834128632171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3364027839349463416173241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364894623381 : Int) * (-364894623381 : Int) * (3364027839349463416173241 : Int) = (133148086172361831871161 : Int) * 1834128632171 * 1834128632171 := rfl
  have hBridge8 : (q11EdgeS004G021082P03LogY * q11EdgeS004G021082P03LogY) = N3.frac (133148086172361831871161) (3364027839349463416173241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082P03LogY ^ 2) = (q11EdgeS004G021082P03LogY * q11EdgeS004G021082P03LogY) := pow_two q11EdgeS004G021082P03LogY
  have hBridge10 : (q11EdgeS004G021082P03LogY ^ 2) = N3.frac (133148086172361831871161) (3364027839349463416173241) := hBridge9.trans hBridge8
  have hInt11 : (11316683303918219242559775820955869839332524444081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3364027839349463416173241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (38069637683482154118414520096690593792360810190339213769926853107913036521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17728412851362692055906372581674371870503487921 : Int) * (133148086172361831871161 : Int) * (38069637683482154118414520096690593792360810190339213769926853107913036521 : Int) = (2360504242032446654280444820303972206670822499004172749029632391746281 : Int) * 11316683303918219242559775820955869839332524444081 * 3364027839349463416173241 := rfl
  have hBridge15 : (q11EdgeS004G021082P03LogP2 * (q11EdgeS004G021082P03LogY ^ 2)) = N3.frac (2360504242032446654280444820303972206670822499004172749029632391746281) (38069637683482154118414520096690593792360810190339213769926853107913036521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (38069637683482154118414520096690593792360810190339213769926853107913036521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (38069637683482154118414520096690593792360810190339213769926853107913036521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2360504242032446654280444820303972206670822499004172749029632391746281 : Int) * 38069637683482154118414520096690593792360810190339213769926853107913036521 = (2360504242032446654280444820303972206670822499004172749029632391746281 : Int) * 38069637683482154118414520096690593792360810190339213769926853107913036521 := rfl
  have hBridge19 : (q11EdgeS004G021082P03LogP2 * (q11EdgeS004G021082P03LogY ^ 2)) = q11EdgeS004G021082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082P03LogY ^ 2) 2 q11EdgeS004G021082P03LogP2 q11EdgeS004G021082P03LogP3 q11EdgeS004G021082P03LogP2_exact hBridge19
theorem q11EdgeS004G021082P03LogP4_exact : (q11EdgeS004G021082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G021082P03LogP4 := by
  have hBridge1 : q11EdgeS004G021082P03LogP4 = N3.frac (314296622228361857210903837786917554027081664003864619286569200962644561283867864626592902241) (128067321001181382551382170602275867845560746090713582568232005809660557937605112451829378095934561) := rfl
  have hBridge2 : q11EdgeS004G021082P03LogP3 = N3.frac (2360504242032446654280444820303972206670822499004172749029632391746281) (38069637683482154118414520096690593792360810190339213769926853107913036521) := rfl
  have hBridge3 : q11EdgeS004G021082P03LogY = N3.frac (-364894623381) (1834128632171) := rfl
  have hInt4 : (1834128632171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834128632171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3364027839349463416173241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364894623381 : Int) * (-364894623381 : Int) * (3364027839349463416173241 : Int) = (133148086172361831871161 : Int) * 1834128632171 * 1834128632171 := rfl
  have hBridge8 : (q11EdgeS004G021082P03LogY * q11EdgeS004G021082P03LogY) = N3.frac (133148086172361831871161) (3364027839349463416173241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082P03LogY ^ 2) = (q11EdgeS004G021082P03LogY * q11EdgeS004G021082P03LogY) := pow_two q11EdgeS004G021082P03LogY
  have hBridge10 : (q11EdgeS004G021082P03LogY ^ 2) = N3.frac (133148086172361831871161) (3364027839349463416173241) := hBridge9.trans hBridge8
  have hInt11 : (38069637683482154118414520096690593792360810190339213769926853107913036521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3364027839349463416173241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (128067321001181382551382170602275867845560746090713582568232005809660557937605112451829378095934561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2360504242032446654280444820303972206670822499004172749029632391746281 : Int) * (133148086172361831871161 : Int) * (128067321001181382551382170602275867845560746090713582568232005809660557937605112451829378095934561 : Int) = (314296622228361857210903837786917554027081664003864619286569200962644561283867864626592902241 : Int) * 38069637683482154118414520096690593792360810190339213769926853107913036521 * 3364027839349463416173241 := rfl
  have hBridge15 : (q11EdgeS004G021082P03LogP3 * (q11EdgeS004G021082P03LogY ^ 2)) = N3.frac (314296622228361857210903837786917554027081664003864619286569200962644561283867864626592902241) (128067321001181382551382170602275867845560746090713582568232005809660557937605112451829378095934561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (128067321001181382551382170602275867845560746090713582568232005809660557937605112451829378095934561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (128067321001181382551382170602275867845560746090713582568232005809660557937605112451829378095934561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (314296622228361857210903837786917554027081664003864619286569200962644561283867864626592902241 : Int) * 128067321001181382551382170602275867845560746090713582568232005809660557937605112451829378095934561 = (314296622228361857210903837786917554027081664003864619286569200962644561283867864626592902241 : Int) * 128067321001181382551382170602275867845560746090713582568232005809660557937605112451829378095934561 := rfl
  have hBridge19 : (q11EdgeS004G021082P03LogP3 * (q11EdgeS004G021082P03LogY ^ 2)) = q11EdgeS004G021082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082P03LogY ^ 2) 3 q11EdgeS004G021082P03LogP3 q11EdgeS004G021082P03LogP4 q11EdgeS004G021082P03LogP3_exact hBridge19
theorem q11EdgeS004G021082P03LogP5_exact : (q11EdgeS004G021082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G021082P03LogP5 := by
  have hBridge1 : q11EdgeS004G021082P03LogP5 = N3.frac (41847993740144177761235853887896430694095811416247773139144760966347167621691999716835524196289557463830062580171801) (430822033158878366288586366573877888945101403183754003520759788209901573630854928572492376566929753131071919690238175282201) := rfl
  have hBridge2 : q11EdgeS004G021082P03LogP4 = N3.frac (314296622228361857210903837786917554027081664003864619286569200962644561283867864626592902241) (128067321001181382551382170602275867845560746090713582568232005809660557937605112451829378095934561) := rfl
  have hBridge3 : q11EdgeS004G021082P03LogY = N3.frac (-364894623381) (1834128632171) := rfl
  have hInt4 : (1834128632171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834128632171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3364027839349463416173241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364894623381 : Int) * (-364894623381 : Int) * (3364027839349463416173241 : Int) = (133148086172361831871161 : Int) * 1834128632171 * 1834128632171 := rfl
  have hBridge8 : (q11EdgeS004G021082P03LogY * q11EdgeS004G021082P03LogY) = N3.frac (133148086172361831871161) (3364027839349463416173241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082P03LogY ^ 2) = (q11EdgeS004G021082P03LogY * q11EdgeS004G021082P03LogY) := pow_two q11EdgeS004G021082P03LogY
  have hBridge10 : (q11EdgeS004G021082P03LogY ^ 2) = N3.frac (133148086172361831871161) (3364027839349463416173241) := hBridge9.trans hBridge8
  have hInt11 : (128067321001181382551382170602275867845560746090713582568232005809660557937605112451829378095934561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3364027839349463416173241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (430822033158878366288586366573877888945101403183754003520759788209901573630854928572492376566929753131071919690238175282201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (314296622228361857210903837786917554027081664003864619286569200962644561283867864626592902241 : Int) * (133148086172361831871161 : Int) * (430822033158878366288586366573877888945101403183754003520759788209901573630854928572492376566929753131071919690238175282201 : Int) = (41847993740144177761235853887896430694095811416247773139144760966347167621691999716835524196289557463830062580171801 : Int) * 128067321001181382551382170602275867845560746090713582568232005809660557937605112451829378095934561 * 3364027839349463416173241 := rfl
  have hBridge15 : (q11EdgeS004G021082P03LogP4 * (q11EdgeS004G021082P03LogY ^ 2)) = N3.frac (41847993740144177761235853887896430694095811416247773139144760966347167621691999716835524196289557463830062580171801) (430822033158878366288586366573877888945101403183754003520759788209901573630854928572492376566929753131071919690238175282201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (430822033158878366288586366573877888945101403183754003520759788209901573630854928572492376566929753131071919690238175282201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (430822033158878366288586366573877888945101403183754003520759788209901573630854928572492376566929753131071919690238175282201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (41847993740144177761235853887896430694095811416247773139144760966347167621691999716835524196289557463830062580171801 : Int) * 430822033158878366288586366573877888945101403183754003520759788209901573630854928572492376566929753131071919690238175282201 = (41847993740144177761235853887896430694095811416247773139144760966347167621691999716835524196289557463830062580171801 : Int) * 430822033158878366288586366573877888945101403183754003520759788209901573630854928572492376566929753131071919690238175282201 := rfl
  have hBridge19 : (q11EdgeS004G021082P03LogP4 * (q11EdgeS004G021082P03LogY ^ 2)) = q11EdgeS004G021082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082P03LogY ^ 2) 4 q11EdgeS004G021082P03LogP4 q11EdgeS004G021082P03LogP5 q11EdgeS004G021082P03LogP4_exact hBridge19
theorem q11EdgeS004G021082P03LogP6_exact : (q11EdgeS004G021082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G021082P03LogP6 := by
  have hBridge1 : q11EdgeS004G021082P03LogP6 = N3.frac (5571980276653175494136447697322902954772794032323037700273707096722070850236878144951905305268719519731410686819369883233543062332677330961) (1449297313351604473680046589568570149126008037157360652553266203932850338971312964502306529243185064520188129719186044348694170220420277182679783441) := rfl
  have hBridge2 : q11EdgeS004G021082P03LogP5 = N3.frac (41847993740144177761235853887896430694095811416247773139144760966347167621691999716835524196289557463830062580171801) (430822033158878366288586366573877888945101403183754003520759788209901573630854928572492376566929753131071919690238175282201) := rfl
  have hBridge3 : q11EdgeS004G021082P03LogY = N3.frac (-364894623381) (1834128632171) := rfl
  have hInt4 : (1834128632171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834128632171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3364027839349463416173241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364894623381 : Int) * (-364894623381 : Int) * (3364027839349463416173241 : Int) = (133148086172361831871161 : Int) * 1834128632171 * 1834128632171 := rfl
  have hBridge8 : (q11EdgeS004G021082P03LogY * q11EdgeS004G021082P03LogY) = N3.frac (133148086172361831871161) (3364027839349463416173241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082P03LogY ^ 2) = (q11EdgeS004G021082P03LogY * q11EdgeS004G021082P03LogY) := pow_two q11EdgeS004G021082P03LogY
  have hBridge10 : (q11EdgeS004G021082P03LogY ^ 2) = N3.frac (133148086172361831871161) (3364027839349463416173241) := hBridge9.trans hBridge8
  have hInt11 : (430822033158878366288586366573877888945101403183754003520759788209901573630854928572492376566929753131071919690238175282201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3364027839349463416173241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1449297313351604473680046589568570149126008037157360652553266203932850338971312964502306529243185064520188129719186044348694170220420277182679783441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41847993740144177761235853887896430694095811416247773139144760966347167621691999716835524196289557463830062580171801 : Int) * (133148086172361831871161 : Int) * (1449297313351604473680046589568570149126008037157360652553266203932850338971312964502306529243185064520188129719186044348694170220420277182679783441 : Int) = (5571980276653175494136447697322902954772794032323037700273707096722070850236878144951905305268719519731410686819369883233543062332677330961 : Int) * 430822033158878366288586366573877888945101403183754003520759788209901573630854928572492376566929753131071919690238175282201 * 3364027839349463416173241 := rfl
  have hBridge15 : (q11EdgeS004G021082P03LogP5 * (q11EdgeS004G021082P03LogY ^ 2)) = N3.frac (5571980276653175494136447697322902954772794032323037700273707096722070850236878144951905305268719519731410686819369883233543062332677330961) (1449297313351604473680046589568570149126008037157360652553266203932850338971312964502306529243185064520188129719186044348694170220420277182679783441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1449297313351604473680046589568570149126008037157360652553266203932850338971312964502306529243185064520188129719186044348694170220420277182679783441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1449297313351604473680046589568570149126008037157360652553266203932850338971312964502306529243185064520188129719186044348694170220420277182679783441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5571980276653175494136447697322902954772794032323037700273707096722070850236878144951905305268719519731410686819369883233543062332677330961 : Int) * 1449297313351604473680046589568570149126008037157360652553266203932850338971312964502306529243185064520188129719186044348694170220420277182679783441 = (5571980276653175494136447697322902954772794032323037700273707096722070850236878144951905305268719519731410686819369883233543062332677330961 : Int) * 1449297313351604473680046589568570149126008037157360652553266203932850338971312964502306529243185064520188129719186044348694170220420277182679783441 := rfl
  have hBridge19 : (q11EdgeS004G021082P03LogP5 * (q11EdgeS004G021082P03LogY ^ 2)) = q11EdgeS004G021082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082P03LogY ^ 2) 5 q11EdgeS004G021082P03LogP5 q11EdgeS004G021082P03LogP6 q11EdgeS004G021082P03LogP5_exact hBridge19
def q11EdgeS004G021082P03LogPositive : QI := ⟨((1080844399893 : Rat) / 1099511627776), ((540422201699 : Rat) / 549755813888)⟩
theorem q11EdgeS004G021082P03LogPositive_exact : logPos q11EdgeS004G021082P03LogArgument q11EdgeS004G021082P03LogK = q11EdgeS004G021082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G021082P03LogArgument q11EdgeS004G021082P03LogK q11EdgeS004G021082P03LogDown q11EdgeS004G021082P03LogUp q11EdgeS004G021082P03LogY q11EdgeS004G021082P03LogH0 q11EdgeS004G021082P03LogP6 q11EdgeS004G021082P03LogPositive
    q11EdgeS004G021082P03LogDown_exact q11EdgeS004G021082P03LogUp_exact q11EdgeS004G021082P03LogY_exact q11EdgeS004G021082P03LogH0_exact q11EdgeS004G021082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G021082P03LogDown = N3.frac (734617004395) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G021082P03LogUp = N3.frac (183654251099) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G021082P03LogY = N3.frac (-364894623381) (1834128632171) := rfl
  have hBridge7 : q11EdgeS004G021082P03LogH0 = N3.frac (168108296642340717613331975785809671353302598404146075931042767597875115383172148189685595988334404501607476113891359441115692) (165866482766168171021105751130942987243864040225745291355492518460812105847879147500409564978267954955462689080741697483647385) := rfl
  have hBridge8 : q11EdgeS004G021082P03LogP6 = N3.frac (5571980276653175494136447697322902954772794032323037700273707096722070850236878144951905305268719519731410686819369883233543062332677330961) (1449297313351604473680046589568570149126008037157360652553266203932850338971312964502306529243185064520188129719186044348694170220420277182679783441) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (734617004395 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 734617004394 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G021082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1834128632171 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1834128632170 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-364894623381 : Int) * 1 < (0 : Int) * 1834128632171 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 364894623380 rfl
  have hBridge16 : q11EdgeS004G021082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G021082P03LogY) = N3.frac (364894623381) (1834128632171) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-364894623381) (1834128632171))
  have hInt18 : (1834128632171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (165866482766168171021105751130942987243864040225745291355492518460812105847879147500409564978267954955462689080741697483647385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (304220465158926771949897491693737997506973053311939933292893363392553273964608651006239749075875749563184223148086226983846850890131022835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-364894623381 : Int) * (168108296642340717613331975785809671353302598404146075931042767597875115383172148189685595988334404501607476113891359441115692 : Int) * (304220465158926771949897491693737997506973053311939933292893363392553273964608651006239749075875749563184223148086226983846850890131022835 : Int) = (-61341813590528343011798044488887631552610736235209574005766879609230550283614520518764046496963807000098971005672341065616009078789194652 : Int) * 1834128632171 * 165866482766168171021105751130942987243864040225745291355492518460812105847879147500409564978267954955462689080741697483647385 := rfl
  have hBridge22 : (q11EdgeS004G021082P03LogY * q11EdgeS004G021082P03LogH0) = N3.frac (-61341813590528343011798044488887631552610736235209574005766879609230550283614520518764046496963807000098971005672341065616009078789194652) (304220465158926771949897491693737997506973053311939933292893363392553273964608651006239749075875749563184223148086226983846850890131022835) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (304220465158926771949897491693737997506973053311939933292893363392553273964608651006239749075875749563184223148086226983846850890131022835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (304220465158926771949897491693737997506973053311939933292893363392553273964608651006239749075875749563184223148086226983846850890131022835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-61341813590528343011798044488887631552610736235209574005766879609230550283614520518764046496963807000098971005672341065616009078789194652 : Int) * (304220465158926771949897491693737997506973053311939933292893363392553273964608651006239749075875749563184223148086226983846850890131022835 : Int) = (-122683627181056686023596088977775263105221472470419148011533759218461100567229041037528092993927614000197942011344682131232018157578389304 : Int) * 1 * 304220465158926771949897491693737997506973053311939933292893363392553273964608651006239749075875749563184223148086226983846850890131022835 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G021082P03LogY * q11EdgeS004G021082P03LogH0)) = N3.frac (-122683627181056686023596088977775263105221472470419148011533759218461100567229041037528092993927614000197942011344682131232018157578389304) (304220465158926771949897491693737997506973053311939933292893363392553273964608651006239749075875749563184223148086226983846850890131022835) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1834128632171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1449297313351604473680046589568570149126008037157360652553266203932850338971312964502306529243185064520188129719186044348694170220420277182679783441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2658197698946683488898988222020955004628746612312982436752058121337800332950707942790574552255365434211829036777441413856742582996381284561821152694935825680411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (364894623381 : Int) * (5571980276653175494136447697322902954772794032323037700273707096722070850236878144951905305268719519731410686819369883233543062332677330961 : Int) * (2658197698946683488898988222020955004628746612312982436752058121337800332950707942790574552255365434211829036777441413856742582996381284561821152694935825680411 : Int) = (2033185644535720659090617656339845355627430754849599182171238711675106982527584105339415412724405244152516300842792514318237642196127702010410385799141 : Int) * 1834128632171 * 1449297313351604473680046589568570149126008037157360652553266203932850338971312964502306529243185064520188129719186044348694170220420277182679783441 := rfl
  have hBridge32 : ((-q11EdgeS004G021082P03LogY) * q11EdgeS004G021082P03LogP6) = N3.frac (2033185644535720659090617656339845355627430754849599182171238711675106982527584105339415412724405244152516300842792514318237642196127702010410385799141) (2658197698946683488898988222020955004628746612312982436752058121337800332950707942790574552255365434211829036777441413856742582996381284561821152694935825680411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1834128632171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1834128632171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3364027839349463416173241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-364894623381 : Int) * (-364894623381 : Int) * (3364027839349463416173241 : Int) = (133148086172361831871161 : Int) * 1834128632171 * 1834128632171 := rfl
  have hBridge37 : (q11EdgeS004G021082P03LogY * q11EdgeS004G021082P03LogY) = N3.frac (133148086172361831871161) (3364027839349463416173241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G021082P03LogY ^ 2) = (q11EdgeS004G021082P03LogY * q11EdgeS004G021082P03LogY) := pow_two q11EdgeS004G021082P03LogY
  have hBridge39 : (q11EdgeS004G021082P03LogY ^ 2) = N3.frac (133148086172361831871161) (3364027839349463416173241) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3364027839349463416173241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3364027839349463416173241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3364027839349463416173241 - (133148086172361831871161 : Int) * 1) * (3364027839349463416173241 : Int) = (3230879753177101584302080 : Int) * 1 * 3364027839349463416173241 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G021082P03LogY ^ 2)) = N3.frac (3230879753177101584302080) (3364027839349463416173241) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2658197698946683488898988222020955004628746612312982436752058121337800332950707942790574552255365434211829036777441413856742582996381284561821152694935825680411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3364027839349463416173241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2552986341257393145608659214302145420050017118941438121303758999523554102532836766082710979183336765580403988607411667251052665168132613891212027489634935111680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3230879753177101584302080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (2033185644535720659090617656339845355627430754849599182171238711675106982527584105339415412724405244152516300842792514318237642196127702010410385799141 : Int) * 3364027839349463416173241 * (2552986341257393145608659214302145420050017118941438121303758999523554102532836766082710979183336765580403988607411667251052665168132613891212027489634935111680 : Int) = (2033185644535720659090617656339845355627430754849599182171238711675106982527584105339415412724405244152516300842792514318237642196127702010410385799141 : Int) * 2658197698946683488898988222020955004628746612312982436752058121337800332950707942790574552255365434211829036777441413856742582996381284561821152694935825680411 * (3230879753177101584302080 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G021082P03LogY) * q11EdgeS004G021082P03LogP6) / ((1 : Rat) - (q11EdgeS004G021082P03LogY ^ 2))) = N3.frac (2033185644535720659090617656339845355627430754849599182171238711675106982527584105339415412724405244152516300842792514318237642196127702010410385799141) (2552986341257393145608659214302145420050017118941438121303758999523554102532836766082710979183336765580403988607411667251052665168132613891212027489634935111680) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2552986341257393145608659214302145420050017118941438121303758999523554102532836766082710979183336765580403988607411667251052665168132613891212027489634935111680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1276493170628696572804329607151072710025008559470719060651879499761777051266418383041355489591668382790201994303705833625526332584066306945606013744817467555840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (2033185644535720659090617656339845355627430754849599182171238711675106982527584105339415412724405244152516300842792514318237642196127702010410385799141 : Int) * (1276493170628696572804329607151072710025008559470719060651879499761777051266418383041355489591668382790201994303705833625526332584066306945606013744817467555840 : Int) = (2033185644535720659090617656339845355627430754849599182171238711675106982527584105339415412724405244152516300842792514318237642196127702010410385799141 : Int) * 1 * 2552986341257393145608659214302145420050017118941438121303758999523554102532836766082710979183336765580403988607411667251052665168132613891212027489634935111680 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G021082P03LogY) * q11EdgeS004G021082P03LogP6) / ((1 : Rat) - (q11EdgeS004G021082P03LogY ^ 2)))) = N3.frac (2033185644535720659090617656339845355627430754849599182171238711675106982527584105339415412724405244152516300842792514318237642196127702010410385799141) (1276493170628696572804329607151072710025008559470719060651879499761777051266418383041355489591668382790201994303705833625526332584066306945606013744817467555840) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS004G021082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G021082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G021082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G021082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((183654251099 : Int) * 1099511627776 - (734617004395 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G021082P03LogUp - q11EdgeS004G021082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (734617004395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (734617004395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (734617004395 : Int) = (1 : Int) * 1099511627776 * (734617004395 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G021082P03LogUp - q11EdgeS004G021082P03LogDown) / q11EdgeS004G021082P03LogDown) = N3.frac (1) (734617004395) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (304220465158926771949897491693737997506973053311939933292893363392553273964608651006239749075875749563184223148086226983846850890131022835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1276493170628696572804329607151072710025008559470719060651879499761777051266418383041355489591668382790201994303705833625526332584066306945606013744817467555840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (98289974138409636105933379750632598671925659079245367670194721481656832947514215494184372698558465474845553561385349189165527608973105634811663058350945001799680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-122683627181056686023596088977775263105221472470419148011533759218461100567229041037528092993927614000197942011344682131232018157578389304 : Int) * 1276493170628696572804329607151072710025008559470719060651879499761777051266418383041355489591668382790201994303705833625526332584066306945606013744817467555840 - (2033185644535720659090617656339845355627430754849599182171238711675106982527584105339415412724405244152516300842792514318237642196127702010410385799141 : Int) * 304220465158926771949897491693737997506973053311939933292893363392553273964608651006239749075875749563184223148086226983846850890131022835) * (98289974138409636105933379750632598671925659079245367670194721481656832947514215494184372698558465474845553561385349189165527608973105634811663058350945001799680 : Int) = (-39637604867115692305311045561547929238076573426900363089231493006739417688897768148554768085202752524897127598654046693189773593389605386909015485496433444229089 : Int) * 304220465158926771949897491693737997506973053311939933292893363392553273964608651006239749075875749563184223148086226983846850890131022835 * 1276493170628696572804329607151072710025008559470719060651879499761777051266418383041355489591668382790201994303705833625526332584066306945606013744817467555840 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G021082P03LogY * q11EdgeS004G021082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G021082P03LogY) * q11EdgeS004G021082P03LogP6) / ((1 : Rat) - (q11EdgeS004G021082P03LogY ^ 2))))) = N3.frac (-39637604867115692305311045561547929238076573426900363089231493006739417688897768148554768085202752524897127598654046693189773593389605386909015485496433444229089) (98289974138409636105933379750632598671925659079245367670194721481656832947514215494184372698558465474845553561385349189165527608973105634811663058350945001799680) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G021082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (98289974138409636105933379750632598671925659079245367670194721481656832947514215494184372698558465474845553561385349189165527608973105634811663058350945001799680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (9373662389603580103486383414328822962944570453571831480998489521184619230986997174662053365569922015652232509745154303471138726136503756982008272013754368000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-39637604867115692305311045561547929238076573426900363089231493006739417688897768148554768085202752524897127598654046693189773593389605386909015485496433444229089 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 98289974138409636105933379750632598671925659079245367670194721481656832947514215494184372698558465474845553561385349189165527608973105634811663058350945001799680) * (9373662389603580103486383414328822962944570453571831480998489521184619230986997174662053365569922015652232509745154303471138726136503756982008272013754368000000000000000000000 : Int) = (9214518741186281734565561739898179184062054025994937520674247258277370141894942173011197625993823677312538110249193888932619261469827574576150542750160052098592193929571426287 : Int) * 98289974138409636105933379750632598671925659079245367670194721481656832947514215494184372698558465474845553561385349189165527608973105634811663058350945001799680 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G021082P03LogY * q11EdgeS004G021082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G021082P03LogY) * q11EdgeS004G021082P03LogP6) / ((1 : Rat) - (q11EdgeS004G021082P03LogY ^ 2))))) + ((q11EdgeS004G021082P03LogK : Rat) * L2.lo)) = N3.frac (9214518741186281734565561739898179184062054025994937520674247258277370141894942173011197625993823677312538110249193888932619261469827574576150542750160052098592193929571426287) (9373662389603580103486383414328822962944570453571831480998489521184619230986997174662053365569922015652232509745154303471138726136503756982008272013754368000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (304220465158926771949897491693737997506973053311939933292893363392553273964608651006239749075875749563184223148086226983846850890131022835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1276493170628696572804329607151072710025008559470719060651879499761777051266418383041355489591668382790201994303705833625526332584066306945606013744817467555840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (19657994827681927221186675950126519734385131815849073534038944296331366589502843098836874539711693094969110712277069837833105521794621126962332611670189000359936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-122683627181056686023596088977775263105221472470419148011533759218461100567229041037528092993927614000197942011344682131232018157578389304 : Int) * 1276493170628696572804329607151072710025008559470719060651879499761777051266418383041355489591668382790201994303705833625526332584066306945606013744817467555840 + (2033185644535720659090617656339845355627430754849599182171238711675106982527584105339415412724405244152516300842792514318237642196127702010410385799141 : Int) * 304220465158926771949897491693737997506973053311939933292893363392553273964608651006239749075875749563184223148086226983846850890131022835) * (19657994827681927221186675950126519734385131815849073534038944296331366589502843098836874539711693094969110712277069837833105521794621126962332611670189000359936 : Int) = (-7927520910801020609362012812318562032348077732055205368478643790473731218186258567861363172586555793067743999833307272679945277676201697741069875178646806232275 : Int) * 304220465158926771949897491693737997506973053311939933292893363392553273964608651006239749075875749563184223148086226983846850890131022835 * 1276493170628696572804329607151072710025008559470719060651879499761777051266418383041355489591668382790201994303705833625526332584066306945606013744817467555840 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G021082P03LogY * q11EdgeS004G021082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G021082P03LogY) * q11EdgeS004G021082P03LogP6) / ((1 : Rat) - (q11EdgeS004G021082P03LogY ^ 2))))) = N3.frac (-7927520910801020609362012812318562032348077732055205368478643790473731218186258567861363172586555793067743999833307272679945277676201697741069875178646806232275) (19657994827681927221186675950126519734385131815849073534038944296331366589502843098836874539711693094969110712277069837833105521794621126962332611670189000359936) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (19657994827681927221186675950126519734385131815849073534038944296331366589502843098836874539711693094969110712277069837833105521794621126962332611670189000359936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (734617004395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (98289974138409636105933379750632598671925659079245367670194721481656832947514215494184372698558465474845553561385349189165527608973105634811663058350945001799680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-7927520910801020609362012812318562032348077732055205368478643790473731218186258567861363172586555793067743999833307272679945277676201697741069875178646806232275 : Int) * 734617004395 + (1 : Int) * 19657994827681927221186675950126519734385131815849073534038944296331366589502843098836874539711693094969110712277069837833105521794621126962332611670189000359936) * (98289974138409636105933379750632598671925659079245367670194721481656832947514215494184372698558465474845553561385349189165527608973105634811663058350945001799680 : Int) = (-39637604553871305471270198673767283390296980138314045013690186990788173675828679343333365887379706098602988024312560040937600665768922222353149569712743360655391 : Int) * 19657994827681927221186675950126519734385131815849073534038944296331366589502843098836874539711693094969110712277069837833105521794621126962332611670189000359936 * 734617004395 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G021082P03LogY * q11EdgeS004G021082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G021082P03LogY) * q11EdgeS004G021082P03LogP6) / ((1 : Rat) - (q11EdgeS004G021082P03LogY ^ 2))))) + ((q11EdgeS004G021082P03LogUp - q11EdgeS004G021082P03LogDown) / q11EdgeS004G021082P03LogDown)) = N3.frac (-39637604553871305471270198673767283390296980138314045013690186990788173675828679343333365887379706098602988024312560040937600665768922222353149569712743360655391) (98289974138409636105933379750632598671925659079245367670194721481656832947514215494184372698558465474845553561385349189165527608973105634811663058350945001799680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G021082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (98289974138409636105933379750632598671925659079245367670194721481656832947514215494184372698558465474845553561385349189165527608973105634811663058350945001799680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (9373662389603580103486383414328822962944570453571831480998489521184619230986997174662053365569922015652232509745154303471138726136503756982008272013754368000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-39637604553871305471270198673767283390296980138314045013690186990788173675828679343333365887379706098602988024312560040937600665768922222353149569712743360655391 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 98289974138409636105933379750632598671925659079245367670194721481656832947514215494184372698558465474845553561385349189165527608973105634811663058350945001799680) * (9373662389603580103486383414328822962944570453571831480998489521184619230986997174662053365569922015652232509745154303471138726136503756982008272013754368000000000000000000000 : Int) = (9214518771059594382789193296986789367777059905214715893713984705454278134106234272790776394124896184911654275385397996522518709363299660808736160864787536882081547692837216273 : Int) * 98289974138409636105933379750632598671925659079245367670194721481656832947514215494184372698558465474845553561385349189165527608973105634811663058350945001799680 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G021082P03LogY * q11EdgeS004G021082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G021082P03LogY) * q11EdgeS004G021082P03LogP6) / ((1 : Rat) - (q11EdgeS004G021082P03LogY ^ 2))))) + ((q11EdgeS004G021082P03LogUp - q11EdgeS004G021082P03LogDown) / q11EdgeS004G021082P03LogDown)) + ((q11EdgeS004G021082P03LogK : Rat) * L2.hi)) = N3.frac (9214518771059594382789193296986789367777059905214715893713984705454278134106234272790776394124896184911654275385397996522518709363299660808736160864787536882081547692837216273) (9373662389603580103486383414328822962944570453571831480998489521184619230986997174662053365569922015652232509745154303471138726136503756982008272013754368000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (9373662389603580103486383414328822962944570453571831480998489521184619230986997174662053365569922015652232509745154303471138726136503756982008272013754368000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1080844399893 : Int) * 9373662389603580103486383414328822962944570453571831480998489521184619230986997174662053365569922015652232509745154303471138726136503756982008272013754368000000000000000000000 ≤ (9214518741186281734565561739898179184062054025994937520674247258277370141894942173011197625993823677312538110249193888932619261469827574576150542750160052098592193929571426287 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3521184096022634270128686409726109802242955843221417027817651241519850495238942243132612225792738712919544312186612065579197215914676964586108044584585361510144818877365747712 rfl
  have hInt115 : (9214518741186281734565561739898179184062054025994937520674247258277370141894942173011197625993823677312538110249193888932619261469827574576150542750160052098592193929571426287 : Int) * 1099511627776 < ((1080844399893 : Int)+1) * 9373662389603580103486383414328822962944570453571831480998489521184619230986997174662053365569922015652232509745154303471138726136503756982008272013754368000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5852478293580945833357697004602713160701614610350414453180838279664768735748054931529441139777183302732688197558542237891941510221826792395900227429169006489855181122634252287 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G021082P03LogY * q11EdgeS004G021082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G021082P03LogY) * q11EdgeS004G021082P03LogP6) / ((1 : Rat) - (q11EdgeS004G021082P03LogY ^ 2))))) + ((q11EdgeS004G021082P03LogK : Rat) * L2.lo))) = N3.frac (1080844399893) 1099511627776 := root129_rdn_cert (1080844399893 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (9373662389603580103486383414328822962944570453571831480998489521184619230986997174662053365569922015652232509745154303471138726136503756982008272013754368000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1080844403398 : Int)-1) * 9373662389603580103486383414328822962944570453571831480998489521184619230986997174662053365569922015652232509745154303471138726136503756982008272013754368000000000000000000000 < (9214518771059594382789193296986789367777059905214715893713984705454278134106234272790776394124896184911654275385397996522518709363299660808736160864787536882081547692837216273 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4262787834812359858420457167546968782816658322406581286255291365435771473654504378702025423772340255319429251113710912224288611614364806130300858552330174924824920118785998847 rfl
  have hInt119 : (9214518771059594382789193296986789367777059905214715893713984705454278134106234272790776394124896184911654275385397996522518709363299660808736160864787536882081547692837216273 : Int) * 1099511627776 ≤ (1080844403398 : Int) * 9373662389603580103486383414328822962944570453571831480998489521184619230986997174662053365569922015652232509745154303471138726136503756982008272013754368000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5110874554791220245065926246781854180127912131165250194743198155748847757332492795960027941797581760332803258631443391246850114522138950851707413461424193075175079881214001152 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G021082P03LogY * q11EdgeS004G021082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G021082P03LogY) * q11EdgeS004G021082P03LogP6) / ((1 : Rat) - (q11EdgeS004G021082P03LogY ^ 2))))) + ((q11EdgeS004G021082P03LogUp - q11EdgeS004G021082P03LogDown) / q11EdgeS004G021082P03LogDown)) + ((q11EdgeS004G021082P03LogK : Rat) * L2.hi))) = N3.frac (1080844403398) 1099511627776 := root129_rup_cert (1080844403398 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G021082P03LogPositive.lo = N3.frac (1080844399893) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G021082P03LogPositive.hi = N3.frac (540422201699) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1080844399893 : Int) * 1099511627776 = (1080844399893 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G021082P03LogY * q11EdgeS004G021082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G021082P03LogY) * q11EdgeS004G021082P03LogP6) / ((1 : Rat) - (q11EdgeS004G021082P03LogY ^ 2))))) + ((q11EdgeS004G021082P03LogK : Rat) * L2.lo))) = q11EdgeS004G021082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1080844403398 : Int) * 549755813888 = (540422201699 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G021082P03LogY * q11EdgeS004G021082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G021082P03LogY) * q11EdgeS004G021082P03LogP6) / ((1 : Rat) - (q11EdgeS004G021082P03LogY ^ 2))))) + ((q11EdgeS004G021082P03LogUp - q11EdgeS004G021082P03LogDown) / q11EdgeS004G021082P03LogDown)) + ((q11EdgeS004G021082P03LogK : Rat) * L2.hi))) = q11EdgeS004G021082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G021082P03LogValue : QI := ⟨((1080844399893 : Rat) / 1099511627776), ((540422201699 : Rat) / 549755813888)⟩
theorem q11EdgeS004G021082P03LogValue_exact : logI q11EdgeS004G021082P03LogArgument = q11EdgeS004G021082P03LogValue := by
  refine q11LogI082_exact q11EdgeS004G021082P03LogArgument q11EdgeS004G021082P03LogK q11EdgeS004G021082P03LogPositive q11EdgeS004G021082P03LogValue q11EdgeS004G021082P03LogK_exact q11EdgeS004G021082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G021082P03LogArgument = N3.frac (349430092310950541436385128091700309293681) (130749236436179600881843136642024251562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (130749236436179600881843136642024251562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 130749236436179600881843136642024251562499 rfl
  have hInt7 : (0 : Int) * 130749236436179600881843136642024251562500 < (349430092310950541436385128091700309293681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 349430092310950541436385128091700309293680 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G021082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G021082P03LogPositive.lo = N3.frac (1080844399893) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G021082P03LogPositive.hi = N3.frac (540422201699) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G021082P03LogValue.lo = N3.frac (1080844399893) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G021082P03LogValue.hi = N3.frac (540422201699) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1080844399893 : Int) * 1099511627776 = (1080844399893 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G021082P03LogPositive.lo = q11EdgeS004G021082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (540422201699 : Int) * 549755813888 = (540422201699 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G021082P03LogPositive.hi = q11EdgeS004G021082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G021082P03AtanMagnitude : Rat := ((518630886400275874791 : Rat) / 283640786881250000000)
def q11EdgeS004G021082P03AtanReduced : Rat := ((283640786881250000000 : Rat) / 518630886400275874791)
def q11EdgeS004G021082P03AtanRatio : Rat := ((48650687362224125209 : Rat) / 1320902559681801749582)
def q11EdgeS004G021082P03AtanDown : Rat := ((10124137481 : Rat) / 274877906944)
def q11EdgeS004G021082P03AtanUp : Rat := ((40496549925 : Rat) / 1099511627776)
def q11EdgeS004G021082P03AtanIndex : Nat := 2
theorem q11EdgeS004G021082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G021082P03AtanArgument = q11EdgeS004G021082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS004G021082P03AtanArgument = N3.frac (518630886400275874791) (283640786881250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (283640786881250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 283640786881249999999 rfl
  have hInt5 : (0 : Int) * 283640786881250000000 ≤ (518630886400275874791 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 518630886400275874791 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G021082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G021082P03AtanMagnitude = N3.frac (518630886400275874791) (283640786881250000000) := rfl
  have hInt8 : (283640786881250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (283640786881250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (518630886400275874791 : Int) * 283640786881250000000 = (518630886400275874791 : Int) * 283640786881250000000 := rfl
  have hBridge11 : q11EdgeS004G021082P03AtanArgument = q11EdgeS004G021082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G021082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS004G021082P03AtanMagnitude = q11EdgeS004G021082P03AtanReduced := by
  have hBridge1 : q11EdgeS004G021082P03AtanMagnitude = N3.frac (518630886400275874791) (283640786881250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (283640786881250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 283640786881249999999 rfl
  have hInt5 : (1 : Int) * 283640786881250000000 < (518630886400275874791 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 234990099519025874790 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G021082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (283640786881250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (518630886400275874791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (518630886400275874791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 283640786881250000000 * (518630886400275874791 : Int) = (283640786881250000000 : Int) * 1 * (518630886400275874791 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G021082P03AtanMagnitude) = N3.frac (283640786881250000000) (518630886400275874791) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G021082P03AtanReduced = N3.frac (283640786881250000000) (518630886400275874791) := rfl
  have hInt14 : (518630886400275874791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (518630886400275874791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (283640786881250000000 : Int) * 518630886400275874791 = (283640786881250000000 : Int) * 518630886400275874791 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G021082P03AtanMagnitude) = q11EdgeS004G021082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G021082P03AtanIndex_exact : atIdx q11EdgeS004G021082P03AtanReduced = q11EdgeS004G021082P03AtanIndex := by
  have hBridge1 : q11EdgeS004G021082P03AtanReduced = N3.frac (283640786881250000000) (518630886400275874791) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (518630886400275874791 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 518630886400275874790 rfl
  have hInt12 : (1 : Int) * 518630886400275874791 ≤ (283640786881250000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1750495408649724125209 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G021082P03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (518630886400275874791 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 518630886400275874790 rfl
  have hInt24 : (3 : Int) * 518630886400275874791 ≤ (283640786881250000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 713233635849172375627 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G021082P03AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (518630886400275874791 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 518630886400275874790 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (283640786881250000000 : Int) * 8 < (5 : Int) * 518630886400275874791 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 324028136951379373954 rfl
  have hBridge37 : q11EdgeS004G021082P03AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G021082P03AtanIndex]
theorem q11EdgeS004G021082P03AtanRatio_exact : (q11EdgeS004G021082P03AtanReduced - (q11EdgeS004G021082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS004G021082P03AtanReduced * ((q11EdgeS004G021082P03AtanIndex : Rat) / 4)) = q11EdgeS004G021082P03AtanRatio := by
  have hBridge1 : q11EdgeS004G021082P03AtanReduced = N3.frac (283640786881250000000) (518630886400275874791) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G021082P03AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G021082P03AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G021082P03AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G021082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (518630886400275874791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1037261772800551749582 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((283640786881250000000 : Int) * 2 - (1 : Int) * 518630886400275874791) * (1037261772800551749582 : Int) = (48650687362224125209 : Int) * 518630886400275874791 * 2 := rfl
  have hBridge16 : (q11EdgeS004G021082P03AtanReduced - ((q11EdgeS004G021082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (48650687362224125209) (1037261772800551749582) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (518630886400275874791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (518630886400275874791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (283640786881250000000 : Int) * (1 : Int) * (518630886400275874791 : Int) = (141820393440625000000 : Int) * 518630886400275874791 * 2 := rfl
  have hBridge22 : (q11EdgeS004G021082P03AtanReduced * ((q11EdgeS004G021082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (141820393440625000000) (518630886400275874791) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (518630886400275874791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (518630886400275874791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 518630886400275874791 + (141820393440625000000 : Int) * 1) * (518630886400275874791 : Int) = (660451279840900874791 : Int) * 1 * 518630886400275874791 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G021082P03AtanReduced * ((q11EdgeS004G021082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (660451279840900874791) (518630886400275874791) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1037261772800551749582 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (518630886400275874791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1320902559681801749582 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (660451279840900874791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (48650687362224125209 : Int) * 518630886400275874791 * (1320902559681801749582 : Int) = (48650687362224125209 : Int) * 1037261772800551749582 * (660451279840900874791 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G021082P03AtanReduced - ((q11EdgeS004G021082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G021082P03AtanReduced * ((q11EdgeS004G021082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (48650687362224125209) (1320902559681801749582) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G021082P03AtanRatio = N3.frac (48650687362224125209) (1320902559681801749582) := rfl
  have hInt35 : (1320902559681801749582 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1320902559681801749582 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (48650687362224125209 : Int) * 1320902559681801749582 = (48650687362224125209 : Int) * 1320902559681801749582 := rfl
  have hBridge38 : ((q11EdgeS004G021082P03AtanReduced - ((q11EdgeS004G021082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G021082P03AtanReduced * ((q11EdgeS004G021082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G021082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G021082P03AtanDown_exact : rdn q11EdgeS004G021082P03AtanRatio = q11EdgeS004G021082P03AtanDown := by
  have hBridge1 : q11EdgeS004G021082P03AtanRatio = N3.frac (48650687362224125209) (1320902559681801749582) := rfl
  have hInt2 : 0 < (1320902559681801749582 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (40496549924 : Int) * 1320902559681801749582 ≤ (48650687362224125209 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1166845534067217073416 rfl
  have hInt4 : (48650687362224125209 : Int) * 1099511627776 < ((40496549924 : Int)+1) * 1320902559681801749582 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 154057025614584676165 rfl
  have hBridge5 : (rdn q11EdgeS004G021082P03AtanRatio) = N3.frac (40496549924) 1099511627776 := root129_rdn_cert (40496549924 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G021082P03AtanDown = N3.frac (10124137481) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (40496549924 : Int) * 274877906944 = (10124137481 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G021082P03AtanRatio) = q11EdgeS004G021082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G021082P03AtanUp_exact : rup q11EdgeS004G021082P03AtanRatio = q11EdgeS004G021082P03AtanUp := by
  have hBridge1 : q11EdgeS004G021082P03AtanRatio = N3.frac (48650687362224125209) (1320902559681801749582) := rfl
  have hInt2 : 0 < (1320902559681801749582 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((40496549925 : Int)-1) * 1320902559681801749582 < (48650687362224125209 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1166845534067217073415 rfl
  have hInt4 : (48650687362224125209 : Int) * 1099511627776 ≤ (40496549925 : Int) * 1320902559681801749582 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 154057025614584676166 rfl
  have hBridge5 : (rup q11EdgeS004G021082P03AtanRatio) = N3.frac (40496549925) 1099511627776 := root129_rup_cert (40496549925 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G021082P03AtanUp = N3.frac (40496549925) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (40496549925 : Int) * 1099511627776 = (40496549925 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G021082P03AtanRatio) = q11EdgeS004G021082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G021082P03AtanH0 : Rat := ((8529141620136568884577824235247708957150804427235333484479049327792653704688915140893046874676018852771928685080034453 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS004G021082P03AtanH1 : Rat := ((37613814531974862104746135590654551465093039618833897080691417367683663096545913125520956374267 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS004G021082P03AtanH2 : Rat := ((298642539200930376783405661712712773377231400258028448300724562399049333 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS004G021082P03AtanH3 : Rat := ((564594418448671123618423864346119053554815499935 : Rat) / (693 * 2 ^ 152))
def q11EdgeS004G021082P03AtanH4 : Rat := ((830214017547449856382247 : Rat) / (99 * 2 ^ 76))
def q11EdgeS004G021082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G021082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G021082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G021082P03AtanP1 : Rat := ((102498159734189025361 : Rat) / (1 * 2 ^ 76))
def q11EdgeS004G021082P03AtanP2 : Rat := ((10505872748895328454047145758535101180321 : Rat) / (1 * 2 ^ 152))
def q11EdgeS004G021082P03AtanP3 : Rat := ((1076832623163336924318299626537351228264420511726395703120881 : Rat) / (1 * 2 ^ 228))
def q11EdgeS004G021082P03AtanP4 : Rat := ((110373362215981485116567370904181867777720057195784602373260189729816927357663041 : Rat) / (1 * 2 ^ 304))
def q11EdgeS004G021082P03AtanP5 : Rat := ((11313066510813173833702125652902732366433201902755484087080472249411768686993428062523884126441382801 : Rat) / (1 * 2 ^ 380))
def q11EdgeS004G021082P03AtanP6 : Rat := ((1159568498308833186319533098334034601127729448153155762974123652606651896121907379374518643126242015092861086963298216161 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS004G021082P03AtanH6_exact : hsum (-q11EdgeS004G021082P03AtanDown ^ 2) 6 0 = q11EdgeS004G021082P03AtanH6 := by
  have hBridge1 : q11EdgeS004G021082P03AtanDown = N3.frac (10124137481) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10124137481 : Int) * (10124137481 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (102498159734189025361 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G021082P03AtanDown * q11EdgeS004G021082P03AtanDown) = N3.frac (102498159734189025361) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P03AtanDown ^ 2) = (q11EdgeS004G021082P03AtanDown * q11EdgeS004G021082P03AtanDown) := pow_two q11EdgeS004G021082P03AtanDown
  have hBridge8 : (q11EdgeS004G021082P03AtanDown ^ 2) = N3.frac (102498159734189025361) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G021082P03AtanDown ^ 2)) = N3.frac (-102498159734189025361) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (102498159734189025361) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G021082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G021082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G021082P03AtanH5_exact : hsum (-q11EdgeS004G021082P03AtanDown ^ 2) 5 1 = q11EdgeS004G021082P03AtanH5 := by
  have hBridge1 : q11EdgeS004G021082P03AtanDown = N3.frac (10124137481) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10124137481 : Int) * (10124137481 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (102498159734189025361 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G021082P03AtanDown * q11EdgeS004G021082P03AtanDown) = N3.frac (102498159734189025361) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P03AtanDown ^ 2) = (q11EdgeS004G021082P03AtanDown * q11EdgeS004G021082P03AtanDown) := pow_two q11EdgeS004G021082P03AtanDown
  have hBridge8 : (q11EdgeS004G021082P03AtanDown ^ 2) = N3.frac (102498159734189025361) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G021082P03AtanDown ^ 2)) = N3.frac (-102498159734189025361) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (102498159734189025361) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G021082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G021082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-102498159734189025361 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G021082P03AtanDown ^ 2)) * q11EdgeS004G021082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G021082P03AtanDown ^ 2)) * q11EdgeS004G021082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G021082P03AtanDown ^ 2)) * q11EdgeS004G021082P03AtanH6)) = q11EdgeS004G021082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G021082P03AtanDown ^ 2) 5 0 q11EdgeS004G021082P03AtanH6 q11EdgeS004G021082P03AtanH5 q11EdgeS004G021082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_26faed3134d14123 : q11EdgeS004G021082P03AtanH4 = N3.frac (830214017547449856382247) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G021082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082P03AtanH4_exact : hsum (-q11EdgeS004G021082P03AtanDown ^ 2) 4 2 = q11EdgeS004G021082P03AtanH4 := by
  have hBridge1 : q11EdgeS004G021082P03AtanDown = N3.frac (10124137481) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10124137481 : Int) * (10124137481 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (102498159734189025361 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G021082P03AtanDown * q11EdgeS004G021082P03AtanDown) = N3.frac (102498159734189025361) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P03AtanDown ^ 2) = (q11EdgeS004G021082P03AtanDown * q11EdgeS004G021082P03AtanDown) := pow_two q11EdgeS004G021082P03AtanDown
  have hBridge8 : (q11EdgeS004G021082P03AtanDown ^ 2) = N3.frac (102498159734189025361) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G021082P03AtanDown ^ 2)) = N3.frac (-102498159734189025361) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (102498159734189025361) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G021082P03AtanH4 = N3.frac (830214017547449856382247) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_26faed3134d14123
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G021082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-102498159734189025361 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-102498159734189025361 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G021082P03AtanDown ^ 2)) * q11EdgeS004G021082P03AtanH5) = N3.frac (-102498159734189025361) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-102498159734189025361 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (830214017547449856382247 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G021082P03AtanDown ^ 2)) * q11EdgeS004G021082P03AtanH5)) = N3.frac (830214017547449856382247) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (830214017547449856382247 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (830214017547449856382247 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G021082P03AtanDown ^ 2)) * q11EdgeS004G021082P03AtanH5)) = q11EdgeS004G021082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G021082P03AtanDown ^ 2) 4 1 q11EdgeS004G021082P03AtanH5 q11EdgeS004G021082P03AtanH4 q11EdgeS004G021082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a38f767720894671 : q11EdgeS004G021082P03AtanH3 = N3.frac (564594418448671123618423864346119053554815499935) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G021082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082P03AtanH3_exact : hsum (-q11EdgeS004G021082P03AtanDown ^ 2) 3 3 = q11EdgeS004G021082P03AtanH3 := by
  have hBridge1 : q11EdgeS004G021082P03AtanDown = N3.frac (10124137481) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10124137481 : Int) * (10124137481 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (102498159734189025361 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G021082P03AtanDown * q11EdgeS004G021082P03AtanDown) = N3.frac (102498159734189025361) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P03AtanDown ^ 2) = (q11EdgeS004G021082P03AtanDown * q11EdgeS004G021082P03AtanDown) := pow_two q11EdgeS004G021082P03AtanDown
  have hBridge8 : (q11EdgeS004G021082P03AtanDown ^ 2) = N3.frac (102498159734189025361) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G021082P03AtanDown ^ 2)) = N3.frac (-102498159734189025361) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (102498159734189025361) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G021082P03AtanH3 = N3.frac (564594418448671123618423864346119053554815499935) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_a38f767720894671
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G021082P03AtanH4 = N3.frac (830214017547449856382247) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_26faed3134d14123
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-102498159734189025361 : Int) * (830214017547449856382247 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-85095408984141325808197079411574350393166167 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G021082P03AtanDown ^ 2)) * q11EdgeS004G021082P03AtanH4) = N3.frac (-85095408984141325808197079411574350393166167) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-85095408984141325808197079411574350393166167 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (564594418448671123618423864346119053554815499935 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G021082P03AtanDown ^ 2)) * q11EdgeS004G021082P03AtanH4)) = N3.frac (564594418448671123618423864346119053554815499935) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (564594418448671123618423864346119053554815499935 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (564594418448671123618423864346119053554815499935 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G021082P03AtanDown ^ 2)) * q11EdgeS004G021082P03AtanH4)) = q11EdgeS004G021082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G021082P03AtanDown ^ 2) 3 2 q11EdgeS004G021082P03AtanH4 q11EdgeS004G021082P03AtanH3 q11EdgeS004G021082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_668445c8fa4dd304 : q11EdgeS004G021082P03AtanH2 = N3.frac (298642539200930376783405661712712773377231400258028448300724562399049333) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G021082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082P03AtanH2_exact : hsum (-q11EdgeS004G021082P03AtanDown ^ 2) 2 4 = q11EdgeS004G021082P03AtanH2 := by
  have hBridge1 : q11EdgeS004G021082P03AtanDown = N3.frac (10124137481) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10124137481 : Int) * (10124137481 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (102498159734189025361 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G021082P03AtanDown * q11EdgeS004G021082P03AtanDown) = N3.frac (102498159734189025361) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P03AtanDown ^ 2) = (q11EdgeS004G021082P03AtanDown * q11EdgeS004G021082P03AtanDown) := pow_two q11EdgeS004G021082P03AtanDown
  have hBridge8 : (q11EdgeS004G021082P03AtanDown ^ 2) = N3.frac (102498159734189025361) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G021082P03AtanDown ^ 2)) = N3.frac (-102498159734189025361) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (102498159734189025361) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G021082P03AtanH2 = N3.frac (298642539200930376783405661712712773377231400258028448300724562399049333) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_668445c8fa4dd304
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G021082P03AtanH3 = N3.frac (564594418448671123618423864346119053554815499935) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_a38f767720894671
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-102498159734189025361 : Int) * (564594418448671123618423864346119053554815499935 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-57869888887183451972440314432178306411451419820283873950453608851535 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G021082P03AtanDown ^ 2)) * q11EdgeS004G021082P03AtanH3) = N3.frac (-57869888887183451972440314432178306411451419820283873950453608851535) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-57869888887183451972440314432178306411451419820283873950453608851535 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298642539200930376783405661712712773377231400258028448300724562399049333 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G021082P03AtanDown ^ 2)) * q11EdgeS004G021082P03AtanH3)) = N3.frac (298642539200930376783405661712712773377231400258028448300724562399049333) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298642539200930376783405661712712773377231400258028448300724562399049333 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298642539200930376783405661712712773377231400258028448300724562399049333 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G021082P03AtanDown ^ 2)) * q11EdgeS004G021082P03AtanH3)) = q11EdgeS004G021082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G021082P03AtanDown ^ 2) 2 3 q11EdgeS004G021082P03AtanH3 q11EdgeS004G021082P03AtanH2 q11EdgeS004G021082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_3cfba75eb0501d93 : q11EdgeS004G021082P03AtanH1 = N3.frac (37613814531974862104746135590654551465093039618833897080691417367683663096545913125520956374267) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G021082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082P03AtanH1_exact : hsum (-q11EdgeS004G021082P03AtanDown ^ 2) 1 5 = q11EdgeS004G021082P03AtanH1 := by
  have hBridge1 : q11EdgeS004G021082P03AtanDown = N3.frac (10124137481) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10124137481 : Int) * (10124137481 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (102498159734189025361 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G021082P03AtanDown * q11EdgeS004G021082P03AtanDown) = N3.frac (102498159734189025361) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P03AtanDown ^ 2) = (q11EdgeS004G021082P03AtanDown * q11EdgeS004G021082P03AtanDown) := pow_two q11EdgeS004G021082P03AtanDown
  have hBridge8 : (q11EdgeS004G021082P03AtanDown ^ 2) = N3.frac (102498159734189025361) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G021082P03AtanDown ^ 2)) = N3.frac (-102498159734189025361) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (102498159734189025361) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G021082P03AtanH1 = N3.frac (37613814531974862104746135590654551465093039618833897080691417367683663096545913125520956374267) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_3cfba75eb0501d93
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G021082P03AtanH2 = N3.frac (298642539200930376783405661712712773377231400258028448300724562399049333) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_668445c8fa4dd304
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-102498159734189025361 : Int) * (298642539200930376783405661712712773377231400258028448300724562399049333 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-30610310686440769494740731150756951138096296112604831064458136385303323080549204748227134213 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G021082P03AtanDown ^ 2)) * q11EdgeS004G021082P03AtanH2) = N3.frac (-30610310686440769494740731150756951138096296112604831064458136385303323080549204748227134213) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-30610310686440769494740731150756951138096296112604831064458136385303323080549204748227134213 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37613814531974862104746135590654551465093039618833897080691417367683663096545913125520956374267 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G021082P03AtanDown ^ 2)) * q11EdgeS004G021082P03AtanH2)) = N3.frac (37613814531974862104746135590654551465093039618833897080691417367683663096545913125520956374267) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37613814531974862104746135590654551465093039618833897080691417367683663096545913125520956374267 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37613814531974862104746135590654551465093039618833897080691417367683663096545913125520956374267 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G021082P03AtanDown ^ 2)) * q11EdgeS004G021082P03AtanH2)) = q11EdgeS004G021082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G021082P03AtanDown ^ 2) 1 4 q11EdgeS004G021082P03AtanH2 q11EdgeS004G021082P03AtanH1 q11EdgeS004G021082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_87dab6d26362bfb8 : q11EdgeS004G021082P03AtanH0 = N3.frac (8529141620136568884577824235247708957150804427235333484479049327792653704688915140893046874676018852771928685080034453) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G021082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082P03AtanH0_exact : hsum (-q11EdgeS004G021082P03AtanDown ^ 2) 0 6 = q11EdgeS004G021082P03AtanH0 := by
  have hBridge1 : q11EdgeS004G021082P03AtanDown = N3.frac (10124137481) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10124137481 : Int) * (10124137481 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (102498159734189025361 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G021082P03AtanDown * q11EdgeS004G021082P03AtanDown) = N3.frac (102498159734189025361) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P03AtanDown ^ 2) = (q11EdgeS004G021082P03AtanDown * q11EdgeS004G021082P03AtanDown) := pow_two q11EdgeS004G021082P03AtanDown
  have hBridge8 : (q11EdgeS004G021082P03AtanDown ^ 2) = N3.frac (102498159734189025361) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G021082P03AtanDown ^ 2)) = N3.frac (-102498159734189025361) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (102498159734189025361) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G021082P03AtanH0 = N3.frac (8529141620136568884577824235247708957150804427235333484479049327792653704688915140893046874676018852771928685080034453) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_87dab6d26362bfb8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G021082P03AtanH1 = N3.frac (37613814531974862104746135590654551465093039618833897080691417367683663096545913125520956374267) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_3cfba75eb0501d93
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-102498159734189025361 : Int) * (37613814531974862104746135590654551465093039618833897080691417367683663096545913125520956374267 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-3855346770110519831355386439642407511776608524839809548502962564310416450949532141355161147495690690256689070785387 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G021082P03AtanDown ^ 2)) * q11EdgeS004G021082P03AtanH1) = N3.frac (-3855346770110519831355386439642407511776608524839809548502962564310416450949532141355161147495690690256689070785387) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-3855346770110519831355386439642407511776608524839809548502962564310416450949532141355161147495690690256689070785387 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8529141620136568884577824235247708957150804427235333484479049327792653704688915140893046874676018852771928685080034453 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G021082P03AtanDown ^ 2)) * q11EdgeS004G021082P03AtanH1)) = N3.frac (8529141620136568884577824235247708957150804427235333484479049327792653704688915140893046874676018852771928685080034453) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8529141620136568884577824235247708957150804427235333484479049327792653704688915140893046874676018852771928685080034453 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8529141620136568884577824235247708957150804427235333484479049327792653704688915140893046874676018852771928685080034453 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G021082P03AtanDown ^ 2)) * q11EdgeS004G021082P03AtanH1)) = q11EdgeS004G021082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G021082P03AtanDown ^ 2) 0 5 q11EdgeS004G021082P03AtanH1 q11EdgeS004G021082P03AtanH0 q11EdgeS004G021082P03AtanH1_exact hBridge33
theorem q11EdgeS004G021082P03AtanP0_exact : (q11EdgeS004G021082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G021082P03AtanP0 := by
  have hBridge1 : q11EdgeS004G021082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G021082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_0f8fb8b28d8e323a : q11EdgeS004G021082P03AtanP1 = N3.frac (102498159734189025361) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G021082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082P03AtanP1_exact : (q11EdgeS004G021082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G021082P03AtanP1 := by
  have hBridge1 : q11EdgeS004G021082P03AtanP1 = N3.frac (102498159734189025361) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_0f8fb8b28d8e323a
  have hBridge2 : q11EdgeS004G021082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G021082P03AtanDown = N3.frac (10124137481) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10124137481 : Int) * (10124137481 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (102498159734189025361 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G021082P03AtanDown * q11EdgeS004G021082P03AtanDown) = N3.frac (102498159734189025361) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082P03AtanDown ^ 2) = (q11EdgeS004G021082P03AtanDown * q11EdgeS004G021082P03AtanDown) := pow_two q11EdgeS004G021082P03AtanDown
  have hBridge10 : (q11EdgeS004G021082P03AtanDown ^ 2) = N3.frac (102498159734189025361) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (102498159734189025361 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (102498159734189025361 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G021082P03AtanP0 * (q11EdgeS004G021082P03AtanDown ^ 2)) = N3.frac (102498159734189025361) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (102498159734189025361 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (102498159734189025361 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G021082P03AtanP0 * (q11EdgeS004G021082P03AtanDown ^ 2)) = q11EdgeS004G021082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082P03AtanDown ^ 2) 0 q11EdgeS004G021082P03AtanP0 q11EdgeS004G021082P03AtanP1 q11EdgeS004G021082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_5ae6ca22d8caf5c0 : q11EdgeS004G021082P03AtanP2 = N3.frac (10505872748895328454047145758535101180321) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G021082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082P03AtanP2_exact : (q11EdgeS004G021082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G021082P03AtanP2 := by
  have hBridge1 : q11EdgeS004G021082P03AtanP2 = N3.frac (10505872748895328454047145758535101180321) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_5ae6ca22d8caf5c0
  have hBridge2 : q11EdgeS004G021082P03AtanP1 = N3.frac (102498159734189025361) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_0f8fb8b28d8e323a
  have hBridge3 : q11EdgeS004G021082P03AtanDown = N3.frac (10124137481) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10124137481 : Int) * (10124137481 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (102498159734189025361 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G021082P03AtanDown * q11EdgeS004G021082P03AtanDown) = N3.frac (102498159734189025361) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082P03AtanDown ^ 2) = (q11EdgeS004G021082P03AtanDown * q11EdgeS004G021082P03AtanDown) := pow_two q11EdgeS004G021082P03AtanDown
  have hBridge10 : (q11EdgeS004G021082P03AtanDown ^ 2) = N3.frac (102498159734189025361) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (102498159734189025361 : Int) * (102498159734189025361 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (10505872748895328454047145758535101180321 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G021082P03AtanP1 * (q11EdgeS004G021082P03AtanDown ^ 2)) = N3.frac (10505872748895328454047145758535101180321) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10505872748895328454047145758535101180321 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (10505872748895328454047145758535101180321 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G021082P03AtanP1 * (q11EdgeS004G021082P03AtanDown ^ 2)) = q11EdgeS004G021082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082P03AtanDown ^ 2) 1 q11EdgeS004G021082P03AtanP1 q11EdgeS004G021082P03AtanP2 q11EdgeS004G021082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_cedd4360d1fcd3c0 : q11EdgeS004G021082P03AtanP3 = N3.frac (1076832623163336924318299626537351228264420511726395703120881) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G021082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082P03AtanP3_exact : (q11EdgeS004G021082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G021082P03AtanP3 := by
  have hBridge1 : q11EdgeS004G021082P03AtanP3 = N3.frac (1076832623163336924318299626537351228264420511726395703120881) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_cedd4360d1fcd3c0
  have hBridge2 : q11EdgeS004G021082P03AtanP2 = N3.frac (10505872748895328454047145758535101180321) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_5ae6ca22d8caf5c0
  have hBridge3 : q11EdgeS004G021082P03AtanDown = N3.frac (10124137481) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10124137481 : Int) * (10124137481 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (102498159734189025361 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G021082P03AtanDown * q11EdgeS004G021082P03AtanDown) = N3.frac (102498159734189025361) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082P03AtanDown ^ 2) = (q11EdgeS004G021082P03AtanDown * q11EdgeS004G021082P03AtanDown) := pow_two q11EdgeS004G021082P03AtanDown
  have hBridge10 : (q11EdgeS004G021082P03AtanDown ^ 2) = N3.frac (102498159734189025361) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10505872748895328454047145758535101180321 : Int) * (102498159734189025361 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (1076832623163336924318299626537351228264420511726395703120881 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G021082P03AtanP2 * (q11EdgeS004G021082P03AtanDown ^ 2)) = N3.frac (1076832623163336924318299626537351228264420511726395703120881) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1076832623163336924318299626537351228264420511726395703120881 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (1076832623163336924318299626537351228264420511726395703120881 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G021082P03AtanP2 * (q11EdgeS004G021082P03AtanDown ^ 2)) = q11EdgeS004G021082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082P03AtanDown ^ 2) 2 q11EdgeS004G021082P03AtanP2 q11EdgeS004G021082P03AtanP3 q11EdgeS004G021082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_cdc836bb903ac9bf : q11EdgeS004G021082P03AtanP4 = N3.frac (110373362215981485116567370904181867777720057195784602373260189729816927357663041) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G021082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082P03AtanP4_exact : (q11EdgeS004G021082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G021082P03AtanP4 := by
  have hBridge1 : q11EdgeS004G021082P03AtanP4 = N3.frac (110373362215981485116567370904181867777720057195784602373260189729816927357663041) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_cdc836bb903ac9bf
  have hBridge2 : q11EdgeS004G021082P03AtanP3 = N3.frac (1076832623163336924318299626537351228264420511726395703120881) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_cedd4360d1fcd3c0
  have hBridge3 : q11EdgeS004G021082P03AtanDown = N3.frac (10124137481) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10124137481 : Int) * (10124137481 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (102498159734189025361 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G021082P03AtanDown * q11EdgeS004G021082P03AtanDown) = N3.frac (102498159734189025361) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082P03AtanDown ^ 2) = (q11EdgeS004G021082P03AtanDown * q11EdgeS004G021082P03AtanDown) := pow_two q11EdgeS004G021082P03AtanDown
  have hBridge10 : (q11EdgeS004G021082P03AtanDown ^ 2) = N3.frac (102498159734189025361) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1076832623163336924318299626537351228264420511726395703120881 : Int) * (102498159734189025361 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (110373362215981485116567370904181867777720057195784602373260189729816927357663041 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G021082P03AtanP3 * (q11EdgeS004G021082P03AtanDown ^ 2)) = N3.frac (110373362215981485116567370904181867777720057195784602373260189729816927357663041) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (110373362215981485116567370904181867777720057195784602373260189729816927357663041 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (110373362215981485116567370904181867777720057195784602373260189729816927357663041 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G021082P03AtanP3 * (q11EdgeS004G021082P03AtanDown ^ 2)) = q11EdgeS004G021082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082P03AtanDown ^ 2) 3 q11EdgeS004G021082P03AtanP3 q11EdgeS004G021082P03AtanP4 q11EdgeS004G021082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_8448ac1de0f6016e : q11EdgeS004G021082P03AtanP5 = N3.frac (11313066510813173833702125652902732366433201902755484087080472249411768686993428062523884126441382801) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G021082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082P03AtanP5_exact : (q11EdgeS004G021082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G021082P03AtanP5 := by
  have hBridge1 : q11EdgeS004G021082P03AtanP5 = N3.frac (11313066510813173833702125652902732366433201902755484087080472249411768686993428062523884126441382801) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_8448ac1de0f6016e
  have hBridge2 : q11EdgeS004G021082P03AtanP4 = N3.frac (110373362215981485116567370904181867777720057195784602373260189729816927357663041) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_cdc836bb903ac9bf
  have hBridge3 : q11EdgeS004G021082P03AtanDown = N3.frac (10124137481) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10124137481 : Int) * (10124137481 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (102498159734189025361 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G021082P03AtanDown * q11EdgeS004G021082P03AtanDown) = N3.frac (102498159734189025361) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082P03AtanDown ^ 2) = (q11EdgeS004G021082P03AtanDown * q11EdgeS004G021082P03AtanDown) := pow_two q11EdgeS004G021082P03AtanDown
  have hBridge10 : (q11EdgeS004G021082P03AtanDown ^ 2) = N3.frac (102498159734189025361) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (110373362215981485116567370904181867777720057195784602373260189729816927357663041 : Int) * (102498159734189025361 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (11313066510813173833702125652902732366433201902755484087080472249411768686993428062523884126441382801 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G021082P03AtanP4 * (q11EdgeS004G021082P03AtanDown ^ 2)) = N3.frac (11313066510813173833702125652902732366433201902755484087080472249411768686993428062523884126441382801) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11313066510813173833702125652902732366433201902755484087080472249411768686993428062523884126441382801 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (11313066510813173833702125652902732366433201902755484087080472249411768686993428062523884126441382801 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G021082P03AtanP4 * (q11EdgeS004G021082P03AtanDown ^ 2)) = q11EdgeS004G021082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082P03AtanDown ^ 2) 4 q11EdgeS004G021082P03AtanP4 q11EdgeS004G021082P03AtanP5 q11EdgeS004G021082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a2a7a4fb5f5cf75f : q11EdgeS004G021082P03AtanP6 = N3.frac (1159568498308833186319533098334034601127729448153155762974123652606651896121907379374518643126242015092861086963298216161) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS004G021082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082P03AtanP6_exact : (q11EdgeS004G021082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G021082P03AtanP6 := by
  have hBridge1 : q11EdgeS004G021082P03AtanP6 = N3.frac (1159568498308833186319533098334034601127729448153155762974123652606651896121907379374518643126242015092861086963298216161) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_a2a7a4fb5f5cf75f
  have hBridge2 : q11EdgeS004G021082P03AtanP5 = N3.frac (11313066510813173833702125652902732366433201902755484087080472249411768686993428062523884126441382801) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_8448ac1de0f6016e
  have hBridge3 : q11EdgeS004G021082P03AtanDown = N3.frac (10124137481) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10124137481 : Int) * (10124137481 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (102498159734189025361 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G021082P03AtanDown * q11EdgeS004G021082P03AtanDown) = N3.frac (102498159734189025361) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082P03AtanDown ^ 2) = (q11EdgeS004G021082P03AtanDown * q11EdgeS004G021082P03AtanDown) := pow_two q11EdgeS004G021082P03AtanDown
  have hBridge10 : (q11EdgeS004G021082P03AtanDown ^ 2) = N3.frac (102498159734189025361) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11313066510813173833702125652902732366433201902755484087080472249411768686993428062523884126441382801 : Int) * (102498159734189025361 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (1159568498308833186319533098334034601127729448153155762974123652606651896121907379374518643126242015092861086963298216161 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G021082P03AtanP5 * (q11EdgeS004G021082P03AtanDown ^ 2)) = N3.frac (1159568498308833186319533098334034601127729448153155762974123652606651896121907379374518643126242015092861086963298216161) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1159568498308833186319533098334034601127729448153155762974123652606651896121907379374518643126242015092861086963298216161 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (1159568498308833186319533098334034601127729448153155762974123652606651896121907379374518643126242015092861086963298216161 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G021082P03AtanP5 * (q11EdgeS004G021082P03AtanDown ^ 2)) = q11EdgeS004G021082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082P03AtanDown ^ 2) 5 q11EdgeS004G021082P03AtanP5 q11EdgeS004G021082P03AtanP6 q11EdgeS004G021082P03AtanP5_exact hBridge19
def q11EdgeS004G021082P03AtanSeries : QI := ⟨((84817678691317790104907851286727831957979142859146871023692112964741688441959787874405190045856142601722339210264839390352469993303704549285924772647759 : Rat) / (45045 * 2 ^ 494)), ((84817678693413179007760812585275994779973406850161449086761313335476427591690986985393083384386073098024864099417663560413458830881821417028044203093169 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS004G021082P03AtanShifted : QI := ⟨((109960311225784057904995110168556255624161085347247188705517212111646121449907517053390137967139501516219800808331951402520192508312510043644019607245891524540897934367 : Rat) / (4295825958251953125 * 2 ^ 494)), ((21992062245196777952633636323424086714223918596484236661212722610618816901480655475829693853349976801838267612382468889625708323488580132457468389639137725925971568429 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS004G021082P03AtanPositive : QI := ⟨((47034208199376674907402762528046259906244676472959723999148872324657146506824696415117546581832735727721692830392581197379874770451833150077320969866679401729430018259 : Rat) / (859165191650390625 * 2 ^ 494)), ((235171040997083206396285471303240663963045827868847873785684868840798880165763388692332977255454813806254370065015916187514710493517398254407469800161893651326905631713 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS004G021082P03AtanValue : QI := ⟨((588422317983 : Rat) / 549755813888), ((18388197437 : Rat) / 17179869184)⟩
private theorem root158SharedFracBridge_2625ca35e1a082fc : q11EdgeS004G021082P03AtanSeries.lo = N3.frac (84817678691317790104907851286727831957979142859146871023692112964741688441959787874405190045856142601722339210264839390352469993303704549285924772647759) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G021082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9293b6594a203049 : q11EdgeS004G021082P03AtanSeries.hi = N3.frac (84817678693413179007760812585275994779973406850161449086761313335476427591690986985393083384386073098024864099417663560413458830881821417028044203093169) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G021082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082P03AtanSeries_exact : atser q11EdgeS004G021082P03AtanRatio = q11EdgeS004G021082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G021082P03AtanRatio q11EdgeS004G021082P03AtanDown q11EdgeS004G021082P03AtanUp q11EdgeS004G021082P03AtanH0 q11EdgeS004G021082P03AtanP6 q11EdgeS004G021082P03AtanSeries
    q11EdgeS004G021082P03AtanDown_exact q11EdgeS004G021082P03AtanUp_exact q11EdgeS004G021082P03AtanH0_exact q11EdgeS004G021082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G021082P03AtanDown = N3.frac (10124137481) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G021082P03AtanUp = N3.frac (40496549925) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G021082P03AtanH0 = N3.frac (8529141620136568884577824235247708957150804427235333484479049327792653704688915140893046874676018852771928685080034453) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_87dab6d26362bfb8
  have hBridge7 : q11EdgeS004G021082P03AtanP6 = N3.frac (1159568498308833186319533098334034601127729448153155762974123652606651896121907379374518643126242015092861086963298216161) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_a2a7a4fb5f5cf75f
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (10124137481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10124137481 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G021082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (10124137481 : Int) * (8529141620136568884577824235247708957150804427235333484479049327792653704688915140893046874676018852771928685080034453 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (86350202357181701383092713201501491572469882071073976937748675058753460368094551223143691676197392199210903945277822290388632893 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G021082P03AtanDown * q11EdgeS004G021082P03AtanH0) = N3.frac (86350202357181701383092713201501491572469882071073976937748675058753460368094551223143691676197392199210903945277822290388632893) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (10124137481 : Int) * (1159568498308833186319533098334034601127729448153155762974123652606651896121907379374518643126242015092861086963298216161 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (11739630895515343174994241483263658363228130574474810488357477304483627811447521044736050531207649799678602626051527941616020030441 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G021082P03AtanDown * q11EdgeS004G021082P03AtanP6) = N3.frac (11739630895515343174994241483263658363228130574474810488357477304483627811447521044736050531207649799678602626051527941616020030441) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11739630895515343174994241483263658363228130574474810488357477304483627811447521044736050531207649799678602626051527941616020030441 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (11739630895515343174994241483263658363228130574474810488357477304483627811447521044736050531207649799678602626051527941616020030441 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G021082P03AtanDown * q11EdgeS004G021082P03AtanP6) / (13 : Rat)) = N3.frac (11739630895515343174994241483263658363228130574474810488357477304483627811447521044736050531207649799678602626051527941616020030441) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((86350202357181701383092713201501491572469882071073976937748675058753460368094551223143691676197392199210903945277822290388632893 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (11739630895515343174994241483263658363228130574474810488357477304483627811447521044736050531207649799678602626051527941616020030441 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (84817678691317790104907851286727831957979142859146871023692112964741688441959787874405190045856142601722339210264839390352469993303704549285924772647759 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G021082P03AtanDown * q11EdgeS004G021082P03AtanH0) - ((q11EdgeS004G021082P03AtanDown * q11EdgeS004G021082P03AtanP6) / (13 : Rat))) = N3.frac (84817678691317790104907851286727831957979142859146871023692112964741688441959787874405190045856142601722339210264839390352469993303704549285924772647759) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((86350202357181701383092713201501491572469882071073976937748675058753460368094551223143691676197392199210903945277822290388632893 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (11739630895515343174994241483263658363228130574474810488357477304483627811447521044736050531207649799678602626051527941616020030441 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (84817678691317790186263493392649160160689236338164023480863057845852125126277105594476730779187463441743169391533852502125186191840793184684943583603889 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G021082P03AtanDown * q11EdgeS004G021082P03AtanH0) + ((q11EdgeS004G021082P03AtanDown * q11EdgeS004G021082P03AtanP6) / (13 : Rat))) = N3.frac (84817678691317790186263493392649160160689236338164023480863057845852125126277105594476730779187463441743169391533852502125186191840793184684943583603889) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((40496549925 : Int) * 274877906944 - (10124137481 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS004G021082P03AtanUp - q11EdgeS004G021082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((84817678691317790186263493392649160160689236338164023480863057845852125126277105594476730779187463441743169391533852502125186191840793184684943583603889 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (84817678693413179007760812585275994779973406850161449086761313335476427591690986985393083384386073098024864099417663560413458830881821417028044203093169 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G021082P03AtanDown * q11EdgeS004G021082P03AtanH0) + ((q11EdgeS004G021082P03AtanDown * q11EdgeS004G021082P03AtanP6) / (13 : Rat))) + (q11EdgeS004G021082P03AtanUp - q11EdgeS004G021082P03AtanDown)) = N3.frac (84817678693413179007760812585275994779973406850161449086761313335476427591690986985393083384386073098024864099417663560413458830881821417028044203093169) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G021082P03AtanSeries.lo = N3.frac (84817678691317790104907851286727831957979142859146871023692112964741688441959787874405190045856142601722339210264839390352469993303704549285924772647759) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2625ca35e1a082fc
  have hBridge52 : q11EdgeS004G021082P03AtanSeries.hi = N3.frac (84817678693413179007760812585275994779973406850161449086761313335476427591690986985393083384386073098024864099417663560413458830881821417028044203093169) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9293b6594a203049
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (84817678691317790104907851286727831957979142859146871023692112964741688441959787874405190045856142601722339210264839390352469993303704549285924772647759 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (84817678691317790104907851286727831957979142859146871023692112964741688441959787874405190045856142601722339210264839390352469993303704549285924772647759 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G021082P03AtanDown * q11EdgeS004G021082P03AtanH0) - ((q11EdgeS004G021082P03AtanDown * q11EdgeS004G021082P03AtanP6) / (13 : Rat))) = q11EdgeS004G021082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (84817678693413179007760812585275994779973406850161449086761313335476427591690986985393083384386073098024864099417663560413458830881821417028044203093169 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (84817678693413179007760812585275994779973406850161449086761313335476427591690986985393083384386073098024864099417663560413458830881821417028044203093169 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G021082P03AtanDown * q11EdgeS004G021082P03AtanH0) + ((q11EdgeS004G021082P03AtanDown * q11EdgeS004G021082P03AtanP6) / (13 : Rat))) + (q11EdgeS004G021082P03AtanUp - q11EdgeS004G021082P03AtanDown)) = q11EdgeS004G021082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_bfc6ab83fbc4fccd : q11EdgeS004G021082P03AtanShifted.lo = N3.frac (109960311225784057904995110168556255624161085347247188705517212111646121449907517053390137967139501516219800808331951402520192508312510043644019607245891524540897934367) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G021082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_368a80c9cc995cd2 : q11EdgeS004G021082P03AtanShifted.hi = N3.frac (21992062245196777952633636323424086714223918596484236661212722610618816901480655475829693853349976801838267612382468889625708323488580132457468389639137725925971568429) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G021082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082P03AtanShifted_exact : atanS q11EdgeS004G021082P03AtanReduced = q11EdgeS004G021082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G021082P03AtanReduced q11EdgeS004G021082P03AtanRatio q11EdgeS004G021082P03AtanIndex q11EdgeS004G021082P03AtanSeries q11EdgeS004G021082P03AtanShifted
    q11EdgeS004G021082P03AtanIndex_exact q11EdgeS004G021082P03AtanRatio_exact q11EdgeS004G021082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G021082P03AtanSeries.lo = N3.frac (84817678691317790104907851286727831957979142859146871023692112964741688441959787874405190045856142601722339210264839390352469993303704549285924772647759) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2625ca35e1a082fc
  have hBridge9 : q11EdgeS004G021082P03AtanSeries.hi = N3.frac (84817678693413179007760812585275994779973406850161449086761313335476427591690986985393083384386073098024864099417663560413458830881821417028044203093169) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9293b6594a203049
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (84817678691317790104907851286727831957979142859146871023692112964741688441959787874405190045856142601722339210264839390352469993303704549285924772647759 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (109960311225784057904995110168556255624161085347247188705517212111646121449907517053390137967139501516219800808331951402520192508312510043644019607245891524540897934367 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G021082P03AtanSeries.lo) = N3.frac (109960311225784057904995110168556255624161085347247188705517212111646121449907517053390137967139501516219800808331951402520192508312510043644019607245891524540897934367) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (84817678693413179007760812585275994779973406850161449086761313335476427591690986985393083384386073098024864099417663560413458830881821417028044203093169 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (21992062245196777952633636323424086714223918596484236661212722610618816901480655475829693853349976801838267612382468889625708323488580132457468389639137725925971568429 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G021082P03AtanSeries.hi) = N3.frac (21992062245196777952633636323424086714223918596484236661212722610618816901480655475829693853349976801838267612382468889625708323488580132457468389639137725925971568429) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G021082P03AtanShifted.lo = N3.frac (109960311225784057904995110168556255624161085347247188705517212111646121449907517053390137967139501516219800808331951402520192508312510043644019607245891524540897934367) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_bfc6ab83fbc4fccd
  have hBridge21 : q11EdgeS004G021082P03AtanShifted.hi = N3.frac (21992062245196777952633636323424086714223918596484236661212722610618816901480655475829693853349976801838267612382468889625708323488580132457468389639137725925971568429) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_368a80c9cc995cd2
  have hInt22 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (109960311225784057904995110168556255624161085347247188705517212111646121449907517053390137967139501516219800808331951402520192508312510043644019607245891524540897934367 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (109960311225784057904995110168556255624161085347247188705517212111646121449907517053390137967139501516219800808331951402520192508312510043644019607245891524540897934367 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G021082P03AtanSeries.lo) = q11EdgeS004G021082P03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (21992062245196777952633636323424086714223918596484236661212722610618816901480655475829693853349976801838267612382468889625708323488580132457468389639137725925971568429 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (21992062245196777952633636323424086714223918596484236661212722610618816901480655475829693853349976801838267612382468889625708323488580132457468389639137725925971568429 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G021082P03AtanSeries.hi) = q11EdgeS004G021082P03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G021082P03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_44f5c4537400b97c : q11EdgeS004G021082P03AtanPositive.lo = N3.frac (47034208199376674907402762528046259906244676472959723999148872324657146506824696415117546581832735727721692830392581197379874770451833150077320969866679401729430018259) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G021082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1c7ffbcaaaae4146 : q11EdgeS004G021082P03AtanPositive.hi = N3.frac (235171040997083206396285471303240663963045827868847873785684868840798880165763388692332977255454813806254370065015916187514710493517398254407469800161893651326905631713) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G021082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082P03AtanPositive_exact : atanP q11EdgeS004G021082P03AtanMagnitude = q11EdgeS004G021082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G021082P03AtanMagnitude q11EdgeS004G021082P03AtanReduced q11EdgeS004G021082P03AtanShifted q11EdgeS004G021082P03AtanPositive
    q11EdgeS004G021082P03AtanReduced_exact q11EdgeS004G021082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G021082P03AtanMagnitude = N3.frac (518630886400275874791) (283640786881250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (283640786881250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 283640786881249999999 rfl
  have hInt7 : (1 : Int) * 283640786881250000000 < (518630886400275874791 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 234990099519025874790 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G021082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G021082P03AtanShifted.lo = N3.frac (109960311225784057904995110168556255624161085347247188705517212111646121449907517053390137967139501516219800808331951402520192508312510043644019607245891524540897934367) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_bfc6ab83fbc4fccd
  have hBridge24 : q11EdgeS004G021082P03AtanShifted.hi = N3.frac (21992062245196777952633636323424086714223918596484236661212722610618816901480655475829693853349976801838267612382468889625708323488580132457468389639137725925971568429) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_368a80c9cc995cd2
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) - (21992062245196777952633636323424086714223918596484236661212722610618816901480655475829693853349976801838267612382468889625708323488580132457468389639137725925971568429 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (47034208199376674907402762528046259906244676472959723999148872324657146506824696415117546581832735727721692830392581197379874770451833150077320969866679401729430018259 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G021082P03AtanShifted.hi) = N3.frac (47034208199376674907402762528046259906244676472959723999148872324657146506824696415117546581832735727721692830392581197379874770451833150077320969866679401729430018259) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (109960311225784057904995110168556255624161085347247188705517212111646121449907517053390137967139501516219800808331951402520192508312510043644019607245891524540897934367 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (235171040997083206396285471303240663963045827868847873785684868840798880165763388692332977255454813806254370065015916187514710493517398254407469800161893651326905631713 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G021082P03AtanShifted.lo) = N3.frac (235171040997083206396285471303240663963045827868847873785684868840798880165763388692332977255454813806254370065015916187514710493517398254407469800161893651326905631713) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G021082P03AtanPositive.lo = N3.frac (47034208199376674907402762528046259906244676472959723999148872324657146506824696415117546581832735727721692830392581197379874770451833150077320969866679401729430018259) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_44f5c4537400b97c
  have hBridge46 : q11EdgeS004G021082P03AtanPositive.hi = N3.frac (235171040997083206396285471303240663963045827868847873785684868840798880165763388692332977255454813806254370065015916187514710493517398254407469800161893651326905631713) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1c7ffbcaaaae4146
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (47034208199376674907402762528046259906244676472959723999148872324657146506824696415117546581832735727721692830392581197379874770451833150077320969866679401729430018259 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (47034208199376674907402762528046259906244676472959723999148872324657146506824696415117546581832735727721692830392581197379874770451833150077320969866679401729430018259 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G021082P03AtanShifted.hi) = q11EdgeS004G021082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (235171040997083206396285471303240663963045827868847873785684868840798880165763388692332977255454813806254370065015916187514710493517398254407469800161893651326905631713 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (235171040997083206396285471303240663963045827868847873785684868840798880165763388692332977255454813806254370065015916187514710493517398254407469800161893651326905631713 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G021082P03AtanShifted.lo) = q11EdgeS004G021082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G021082P03AtanValue_exact : atanI q11EdgeS004G021082P03AtanArgument = q11EdgeS004G021082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G021082P03AtanArgument q11EdgeS004G021082P03AtanMagnitude q11EdgeS004G021082P03AtanPositive q11EdgeS004G021082P03AtanValue
    q11EdgeS004G021082P03AtanMagnitude_exact q11EdgeS004G021082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G021082P03AtanArgument = N3.frac (518630886400275874791) (283640786881250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (283640786881250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 283640786881249999999 rfl
  have hInt7 : (0 : Int) * 283640786881250000000 ≤ (518630886400275874791 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 518630886400275874791 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G021082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G021082P03AtanPositive.lo = N3.frac (47034208199376674907402762528046259906244676472959723999148872324657146506824696415117546581832735727721692830392581197379874770451833150077320969866679401729430018259) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_44f5c4537400b97c
  have hBridge10 : q11EdgeS004G021082P03AtanPositive.hi = N3.frac (235171040997083206396285471303240663963045827868847873785684868840798880165763388692332977255454813806254370065015916187514710493517398254407469800161893651326905631713) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1c7ffbcaaaae4146
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1176844635966 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (47034208199376674907402762528046259906244676472959723999148872324657146506824696415117546581832735727721692830392581197379874770451833150077320969866679401729430018259 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 26035158377420286141470378287719433644515020981205935184864645185880406621396950653153916171116954519583118631748007308460904503376121178393013489855428900630491561984 rfl
  have hInt13 : (47034208199376674907402762528046259906244676472959723999148872324657146506824696415117546581832735727721692830392581197379874770451833150077320969866679401729430018259 : Int) * 1099511627776 < ((1176844635966 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 17908330200387173253087136467290933931249230061401447780901206453596115245833156333820830207787731680696382653365668106640799891771860325238811815744571099369508438015 rfl
  have hBridge14 : (rdn q11EdgeS004G021082P03AtanPositive.lo) = N3.frac (1176844635966) 1099511627776 := root129_rdn_cert (1176844635966 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1176844635968 : Int)-1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) < (235171040997083206396285471303240663963045827868847873785684868840798880165763388692332977255454813806254370065015916187514710493517398254407469800161893651326905631713 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 130175801867350108083442442827839760714001683548617026022451414877812388229030808628322905538250002039576858188472766726851781797794385526712484321046193429902197260287 rfl
  have hInt17 : (235171040997083206396285471303240663963045827868847873785684868840798880165763388692332977255454813806254370065015916187514710493517398254407469800161893651326905631713 : Int) * 1099511627776 ≤ (1176844635968 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 89541641021687188889345130947212077164819571664419888806377843319570221107119726306550826356273428961820648237095610348656740177945521991446642206953806570097802739712 rfl
  have hBridge18 : (rup q11EdgeS004G021082P03AtanPositive.hi) = N3.frac (1176844635968) 1099511627776 := root129_rup_cert (1176844635968 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G021082P03AtanValue.lo = N3.frac (588422317983) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G021082P03AtanValue.hi = N3.frac (18388197437) (17179869184) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1176844635966 : Int) * 549755813888 = (588422317983 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G021082P03AtanPositive.lo) = q11EdgeS004G021082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1176844635968 : Int) * 17179869184 = (18388197437 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G021082P03AtanPositive.hi) = q11EdgeS004G021082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G021082P03 : EV := ⟨⟨((60620831767 : Rat) / 549755813888), ((60620833025 : Rat) / 549755813888)⟩, ⟨((1080844399893 : Rat) / 2199023255552), ((540422201699 : Rat) / 1099511627776)⟩, ⟨((588422317983 : Rat) / 549755813888), ((18388197437 : Rat) / 17179869184)⟩⟩
theorem q11EdgeS004G021082P03AtU_exact : edge q11EdgeS004G021082P03U q11EdgeS004G021082Y = q11EdgeS004G021082P03 := by
  refine q11Edge082_exact q11EdgeS004G021082P03U q11EdgeS004G021082Y q11EdgeS004G021082P03LogArgument q11EdgeS004G021082P03AtanArgument q11EdgeS004G021082P03LogValue q11EdgeS004G021082P03AtanValue q11EdgeS004G021082P03
    q11EdgeS004G021082P03LogArgument_exact q11EdgeS004G021082P03AtanArgument_exact q11EdgeS004G021082P03LogValue_exact q11EdgeS004G021082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G021082P03U = N3.frac (518630886400275874791) (361592638802533701250) := rfl
  have hBridge5 : q11EdgeS004G021082Y = N3.frac (226912629505000000) (289274111042026961) := rfl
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
  have hInt17 : 0 < (361592638802533701250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 361592638802533701249 rfl
  have hInt18 : (0 : Int) * 361592638802533701250 ≤ (518630886400275874791 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 518630886400275874791 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G021082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (289274111042026961 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 289274111042026960 rfl
  have hInt22 : (0 : Int) * 289274111042026961 ≤ (226912629505000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 226912629505000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G021082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G021082P03LogValue.lo = N3.frac (1080844399893) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G021082P03LogValue.hi = N3.frac (540422201699) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1080844399893 : Int) * (2199023255552 : Int) = (1080844399893 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082P03LogValue.lo) = N3.frac (1080844399893) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (540422201699 : Int) * (1099511627776 : Int) = (540422201699 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082P03LogValue.hi) = N3.frac (540422201699) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G021082P03AtanValue.lo = N3.frac (588422317983) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G021082P03AtanValue.hi = N3.frac (18388197437) (17179869184) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1080844399893 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1118178855659 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082P03LogValue.lo) - (1 : Rat)) = N3.frac (-1118178855659) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (361592638802533701250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (795150621763186098588971171840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (518630886400275874791 : Int) * (-1118178855659 : Int) * (795150621763186098588971171840000 : Int) = (-579922091064473303495705545792269 : Int) * 361592638802533701250 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G021082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082P03LogValue.lo) - (1 : Rat))) = N3.frac (-579922091064473303495705545792269) (795150621763186098588971171840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (289274111042026961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2484845693009956558090534912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (226912629505000000 : Int) * (588422317983 : Int) * (2484845693009956558090534912 : Int) = (2086257116139840279506484375 : Int) * 289274111042026961 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G021082Y * q11EdgeS004G021082P03AtanValue.lo) = N3.frac (2086257116139840279506484375) (2484845693009956558090534912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (795150621763186098588971171840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2484845693009956558090534912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (795150621763186098588971171840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-579922091064473303495705545792269 : Int) * 2484845693009956558090534912 + (2086257116139840279506484375 : Int) * 795150621763186098588971171840000) * (795150621763186098588971171840000 : Int) = (87680186100275585946369454207731 : Int) * 795150621763186098588971171840000 * 2484845693009956558090534912 := rfl
  have hBridge57 : ((q11EdgeS004G021082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G021082Y * q11EdgeS004G021082P03AtanValue.lo)) = N3.frac (87680186100275585946369454207731) (795150621763186098588971171840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((540422201699 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-559089426077 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082P03LogValue.hi) - (1 : Rat)) = N3.frac (-559089426077) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (361592638802533701250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (397575310881593049294485585920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (518630886400275874791 : Int) * (-559089426077 : Int) * (397575310881593049294485585920000 : Int) = (-289961044623336023331369302324907 : Int) * 361592638802533701250 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G021082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082P03LogValue.hi) - (1 : Rat))) = N3.frac (-289961044623336023331369302324907) (397575310881593049294485585920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (289274111042026961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (77651427906561142440329216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (226912629505000000 : Int) * (18388197437 : Int) * (77651427906561142440329216 : Int) = (65195534879480805916953125 : Int) * 289274111042026961 * 17179869184 := rfl
  have hBridge72 : (q11EdgeS004G021082Y * q11EdgeS004G021082P03AtanValue.hi) = N3.frac (65195534879480805916953125) (77651427906561142440329216) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (397575310881593049294485585920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (77651427906561142440329216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (397575310881593049294485585920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-289961044623336023331369302324907 : Int) * 77651427906561142440329216 + (65195534879480805916953125 : Int) * 397575310881593049294485585920000) * (397575310881593049294485585920000 : Int) = (43840093959605702963430697675093 : Int) * 397575310881593049294485585920000 * 77651427906561142440329216 := rfl
  have hBridge77 : ((q11EdgeS004G021082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G021082Y * q11EdgeS004G021082P03AtanValue.hi)) = N3.frac (43840093959605702963430697675093) (397575310881593049294485585920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (795150621763186098588971171840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (121241663534 : Int) * 795150621763186098588971171840000 ≤ (87680186100275585946369454207731 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 153512273134673053976028570976256 rfl
  have hInt80 : (87680186100275585946369454207731 : Int) * 1099511627776 < ((121241663534 : Int)+1) * 795150621763186098588971171840000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 641638348628513044612942600863743 rfl
  have hBridge81 : (rdn ((q11EdgeS004G021082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G021082Y * q11EdgeS004G021082P03AtanValue.lo))) = N3.frac (121241663534) 1099511627776 := root129_rdn_cert (121241663534 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (397575310881593049294485585920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((121241666050 : Int)-1) * 397575310881593049294485585920000 < (43840093959605702963430697675093 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 145391392772816936752106772103167 rfl
  have hInt84 : (43840093959605702963430697675093 : Int) * 1099511627776 ≤ (121241666050 : Int) * 397575310881593049294485585920000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 252183918108776112542378813816832 rfl
  have hBridge85 : (rup ((q11EdgeS004G021082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G021082Y * q11EdgeS004G021082P03AtanValue.hi))) = N3.frac (121241666050) 1099511627776 := root129_rup_cert (121241666050 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G021082P03.g.lo = N3.frac (60620831767) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (121241663534 : Int) * 549755813888 = (60620831767 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G021082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G021082Y * q11EdgeS004G021082P03AtanValue.lo))) = q11EdgeS004G021082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G021082P03.g.hi = N3.frac (60620833025) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (121241666050 : Int) * 549755813888 = (60620833025 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G021082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G021082Y * q11EdgeS004G021082P03AtanValue.hi))) = q11EdgeS004G021082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G021082P03.l.lo = N3.frac (1080844399893) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1080844399893 : Int) * 2199023255552 = (1080844399893 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082P03LogValue.lo) = q11EdgeS004G021082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G021082P03.l.hi = N3.frac (540422201699) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (540422201699 : Int) * 1099511627776 = (540422201699 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082P03LogValue.hi) = q11EdgeS004G021082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G021082P03.a.lo = N3.frac (588422317983) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (588422317983 : Int) * 549755813888 = (588422317983 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G021082P03AtanValue.lo = q11EdgeS004G021082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G021082P03.a.hi = N3.frac (18388197437) (17179869184) := rfl
  have hInt112 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (18388197437 : Int) * 17179869184 = (18388197437 : Int) * 17179869184 := rfl
  have hBridge115 : q11EdgeS004G021082P03AtanValue.hi = q11EdgeS004G021082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G021082P03_exact : edge (q11EdgeS004G021082X - pinnedEdge 3) q11EdgeS004G021082Y = q11EdgeS004G021082P03 := by
  rw [q11EdgeS004G021082P03U_exact]
  exact q11EdgeS004G021082P03AtU_exact

end Li2Lean.P0.Q11Data
end
