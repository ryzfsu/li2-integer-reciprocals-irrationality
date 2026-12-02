/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G035.Coordinates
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
def q11EdgeS004G035082P02U : Rat := ((1311910864615327829 : Rat) / 1054187765894605000)
def q11EdgeS004G035082P02LogArgument : Rat := ((2839323349608157399342521849141853241 : Rat) / 1111311845761858516815968106025000000)
def q11EdgeS004G035082P02AtanArgument : Rat := ((1311910864615327829 : Rat) / 1057456019375000000)
theorem q11EdgeS004G035082P02U_exact : q11EdgeS004G035082X - pinnedEdge 2 = q11EdgeS004G035082P02U := by
  have hBridge1 : q11EdgeS004G035082X = N3.frac (1839004747562630329) (1054187765894605000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1054187765894605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1054187765894605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1839004747562630329 : Int) * 32 - (16 : Int) * 1054187765894605000) * (1054187765894605000 : Int) = (1311910864615327829 : Int) * 1054187765894605000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G035082X - pinnedEdge 2) = N3.frac (1311910864615327829) (1054187765894605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G035082P02U = N3.frac (1311910864615327829) (1054187765894605000) := rfl
  have hInt9 : (1054187765894605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1054187765894605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1311910864615327829 : Int) * 1054187765894605000 = (1311910864615327829 : Int) * 1054187765894605000 := rfl
  have hBridge12 : (q11EdgeS004G035082X - pinnedEdge 2) = q11EdgeS004G035082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G035082P02LogArgument_exact : q11EdgeS004G035082P02U ^ 2 + q11EdgeS004G035082Y ^ 2 = q11EdgeS004G035082P02LogArgument := by
  have hBridge1 : q11EdgeS004G035082P02U = N3.frac (1311910864615327829) (1054187765894605000) := rfl
  have hInt2 : (1054187765894605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1054187765894605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1111311845761858516815968106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1311910864615327829 : Int) * (1311910864615327829 : Int) * (1111311845761858516815968106025000000 : Int) = (1721110116695737023951896849141853241 : Int) * 1054187765894605000 * 1054187765894605000 := rfl
  have hBridge6 : (q11EdgeS004G035082P02U * q11EdgeS004G035082P02U) = N3.frac (1721110116695737023951896849141853241) (1111311845761858516815968106025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P02U ^ 2) = (q11EdgeS004G035082P02U * q11EdgeS004G035082P02U) := pow_two q11EdgeS004G035082P02U
  have hBridge8 : (q11EdgeS004G035082P02U ^ 2) = N3.frac (1721110116695737023951896849141853241) (1111311845761858516815968106025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082Y = N3.frac (211491203875000) (210837553178921) := rfl
  have hInt10 : (210837553178921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (210837553178921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (44452473830474340672638724241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (211491203875000 : Int) * (211491203875000 : Int) * (44452473830474340672638724241 : Int) = (44728529316496815015625000000 : Int) * 210837553178921 * 210837553178921 := rfl
  have hBridge14 : (q11EdgeS004G035082Y * q11EdgeS004G035082Y) = N3.frac (44728529316496815015625000000) (44452473830474340672638724241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G035082Y ^ 2) = (q11EdgeS004G035082Y * q11EdgeS004G035082Y) := pow_two q11EdgeS004G035082Y
  have hBridge16 : (q11EdgeS004G035082Y ^ 2) = N3.frac (44728529316496815015625000000) (44452473830474340672638724241) := hBridge15.trans hBridge14
  have hInt17 : (1111311845761858516815968106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (44452473830474340672638724241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1111311845761858516815968106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1721110116695737023951896849141853241 : Int) * 44452473830474340672638724241 + (44728529316496815015625000000 : Int) * 1111311845761858516815968106025000000) * (1111311845761858516815968106025000000 : Int) = (2839323349608157399342521849141853241 : Int) * 1111311845761858516815968106025000000 * 44452473830474340672638724241 := rfl
  have hBridge21 : ((q11EdgeS004G035082P02U ^ 2) + (q11EdgeS004G035082Y ^ 2)) = N3.frac (2839323349608157399342521849141853241) (1111311845761858516815968106025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G035082P02LogArgument = N3.frac (2839323349608157399342521849141853241) (1111311845761858516815968106025000000) := rfl
  have hInt23 : (1111311845761858516815968106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1111311845761858516815968106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2839323349608157399342521849141853241 : Int) * 1111311845761858516815968106025000000 = (2839323349608157399342521849141853241 : Int) * 1111311845761858516815968106025000000 := rfl
  have hBridge26 : ((q11EdgeS004G035082P02U ^ 2) + (q11EdgeS004G035082Y ^ 2)) = q11EdgeS004G035082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G035082P02AtanArgument_exact : q11EdgeS004G035082P02U / q11EdgeS004G035082Y = q11EdgeS004G035082P02AtanArgument := by
  have hBridge1 : q11EdgeS004G035082P02U = N3.frac (1311910864615327829) (1054187765894605000) := rfl
  have hBridge2 : q11EdgeS004G035082Y = N3.frac (211491203875000) (210837553178921) := rfl
  have hInt3 : (1054187765894605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (210837553178921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1057456019375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (211491203875000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1311910864615327829 : Int) * 210837553178921 * (1057456019375000000 : Int) = (1311910864615327829 : Int) * 1054187765894605000 * (211491203875000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G035082P02U / q11EdgeS004G035082Y) = N3.frac (1311910864615327829) (1057456019375000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G035082P02AtanArgument = N3.frac (1311910864615327829) (1057456019375000000) := rfl
  have hInt10 : (1057456019375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1057456019375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1311910864615327829 : Int) * 1057456019375000000 = (1311910864615327829 : Int) * 1057456019375000000 := rfl
  have hBridge13 : (q11EdgeS004G035082P02U / q11EdgeS004G035082Y) = q11EdgeS004G035082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G035082P02LogK : Int := 1
def q11EdgeS004G035082P02LogDown : Rat := ((702293656325 : Rat) / 549755813888)
def q11EdgeS004G035082P02LogUp : Rat := ((1404587312651 : Rat) / 1099511627776)
def q11EdgeS004G035082P02LogY : Rat := ((152537842437 : Rat) / 1252049470213)
theorem q11EdgeS004G035082P02LogK_exact : logRed q11EdgeS004G035082P02LogArgument = q11EdgeS004G035082P02LogK := by
  have hBridge1 : q11EdgeS004G035082P02LogArgument = N3.frac (2839323349608157399342521849141853241) (1111311845761858516815968106025000000) := rfl
  have hInt2 : (1111311845761858516815968106025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-65346300456087528277372471181219639 : Int) * 2839323349608157399342521849141853241 + (166955186703947417613161702568107405 : Int) * 1111311845761858516815968106025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G035082P02LogArgument.num = (2839323349608157399342521849141853241 : Int) ∧ q11EdgeS004G035082P02LogArgument.den = (1111311845761858516815968106025000000 : Nat) := N3.canonical hInt2 (-65346300456087528277372471181219639) (166955186703947417613161702568107405) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 121 ≤ 2839323349608157399342521849141853241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (2839323349608157399342521849141853241 : Nat) < 2 ^ (121 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 2839323349608157399342521849141853241 = 121 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 119 ≤ 1111311845761858516815968106025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1111311845761858516815968106025000000 : Nat) < 2 ^ (119 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1111311845761858516815968106025000000 = 119 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (1111311845761858516815968106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4445247383047434067263872424100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2839323349608157399342521849141853241 : Int) * 1 * (4445247383047434067263872424100000000 : Int) = (2839323349608157399342521849141853241 : Int) * 1111311845761858516815968106025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G035082P02LogArgument / pow2z (2 : Int)) = N3.frac (2839323349608157399342521849141853241) (4445247383047434067263872424100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (4445247383047434067263872424100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4445247383047434067263872424099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (2839323349608157399342521849141853241 : Int) * 3 ≤ (4 : Int) * 4445247383047434067263872424100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9263019483365264071027924148974440277 rfl
  have hBridge42 : (q11EdgeS004G035082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (4445247383047434067263872424100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4445247383047434067263872424099999999 rfl
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : (2839323349608157399342521849141853241 : Int) * 3 < (2 : Int) * 4445247383047434067263872424100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 372524717270395936500179300774440276 rfl
  have hBridge46 : (q11EdgeS004G035082P02LogArgument / pow2z (2 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (121 : Int) - 119 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G035082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G035082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2839323349608157399342521849141853241 : Int) - (Nat.log2 1111311845761858516815968106025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS004G035082P02LogArgument 2 he hBridge42 hBridge46
theorem q11EdgeS004G035082P02LogDown_exact : rdn (q11EdgeS004G035082P02LogArgument / pow2z q11EdgeS004G035082P02LogK) = q11EdgeS004G035082P02LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G035082P02LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G035082P02LogK]
  have hBridge8 : pow2z q11EdgeS004G035082P02LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082P02LogArgument = N3.frac (2839323349608157399342521849141853241) (1111311845761858516815968106025000000) := rfl
  have hInt10 : (1111311845761858516815968106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2222623691523717033631936212050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2839323349608157399342521849141853241 : Int) * 1 * (2222623691523717033631936212050000000 : Int) = (2839323349608157399342521849141853241 : Int) * 1111311845761858516815968106025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082P02LogArgument / pow2z q11EdgeS004G035082P02LogK) = N3.frac (2839323349608157399342521849141853241) (2222623691523717033631936212050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2222623691523717033631936212050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1404587312650 : Int) * 2222623691523717033631936212050000000 ≤ (2839323349608157399342521849141853241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 549581911004117223274518308711222016 rfl
  have hInt18 : (2839323349608157399342521849141853241 : Int) * 1099511627776 < ((1404587312650 : Int)+1) * 2222623691523717033631936212050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1673041780519599810357417903338777983 rfl
  have hBridge19 : (rdn (q11EdgeS004G035082P02LogArgument / pow2z q11EdgeS004G035082P02LogK)) = N3.frac (1404587312650) 1099511627776 := root129_rdn_cert (1404587312650 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G035082P02LogDown = N3.frac (702293656325) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1404587312650 : Int) * 549755813888 = (702293656325 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G035082P02LogArgument / pow2z q11EdgeS004G035082P02LogK)) = q11EdgeS004G035082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G035082P02LogUp_exact : rup (q11EdgeS004G035082P02LogArgument / pow2z q11EdgeS004G035082P02LogK) = q11EdgeS004G035082P02LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G035082P02LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G035082P02LogK]
  have hBridge8 : pow2z q11EdgeS004G035082P02LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082P02LogArgument = N3.frac (2839323349608157399342521849141853241) (1111311845761858516815968106025000000) := rfl
  have hInt10 : (1111311845761858516815968106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2222623691523717033631936212050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2839323349608157399342521849141853241 : Int) * 1 * (2222623691523717033631936212050000000 : Int) = (2839323349608157399342521849141853241 : Int) * 1111311845761858516815968106025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082P02LogArgument / pow2z q11EdgeS004G035082P02LogK) = N3.frac (2839323349608157399342521849141853241) (2222623691523717033631936212050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2222623691523717033631936212050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1404587312651 : Int)-1) * 2222623691523717033631936212050000000 < (2839323349608157399342521849141853241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549581911004117223274518308711222015 rfl
  have hInt18 : (2839323349608157399342521849141853241 : Int) * 1099511627776 ≤ (1404587312651 : Int) * 2222623691523717033631936212050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1673041780519599810357417903338777984 rfl
  have hBridge19 : (rup (q11EdgeS004G035082P02LogArgument / pow2z q11EdgeS004G035082P02LogK)) = N3.frac (1404587312651) 1099511627776 := root129_rup_cert (1404587312651 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G035082P02LogUp = N3.frac (1404587312651) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1404587312651 : Int) * 1099511627776 = (1404587312651 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G035082P02LogArgument / pow2z q11EdgeS004G035082P02LogK)) = q11EdgeS004G035082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G035082P02LogY_exact : logCoordinate q11EdgeS004G035082P02LogDown = q11EdgeS004G035082P02LogY := by
  have hBridge1 : q11EdgeS004G035082P02LogDown = N3.frac (702293656325) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((702293656325 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (152537842437 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G035082P02LogDown - (1 : Rat)) = N3.frac (152537842437) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((702293656325 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1252049470213 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G035082P02LogDown + (1 : Rat)) = N3.frac (1252049470213) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1252049470213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1252049470213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (152537842437 : Int) * 549755813888 * (1252049470213 : Int) = (152537842437 : Int) * 549755813888 * (1252049470213 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G035082P02LogDown - (1 : Rat)) / (q11EdgeS004G035082P02LogDown + (1 : Rat))) = N3.frac (152537842437) (1252049470213) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G035082P02LogDown = ((q11EdgeS004G035082P02LogDown - (1 : Rat)) / (q11EdgeS004G035082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G035082P02LogDown = N3.frac (152537842437) (1252049470213) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G035082P02LogY = N3.frac (152537842437) (1252049470213) := rfl
  have hInt23 : (1252049470213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1252049470213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (152537842437 : Int) * 1252049470213 = (152537842437 : Int) * 1252049470213 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G035082P02LogDown = q11EdgeS004G035082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G035082P02LogH0 : Rat := ((3663011330478376046625462742348186923398607238836115492535543554184946104334325949081349555551181957609078110991075853218988 : Rat) / 3644816071797923705311580592800302919370512491326292700236011580594506224230602846428691820907341553473651981997276383071865)
def q11EdgeS004G035082P02LogH1 : Rat := ((2345979920004813575882486931782765181793684348328630333857838242548359504266312819602053700948969601 : Rat) / 6975155509652171632527021033416858136289308249108834656077148918881041753112803885140834689298398755)
def q11EdgeS004G035082P02LogH2 : Rat := ((299814757054909169769095513347782284931468866562506050203418227626897614688 : Rat) / 1483165662178743444365547390392369408959427304454051779771867825418866787465)
def q11EdgeS004G035082P02LogH3 : Rat := ((27347884415486975502326436481302202762109301858631 : Rat) / 189224201102504717943376309383620382259088918374397)
def q11EdgeS004G035082P02LogH4 : Rat := ((17453316774845209059809780 : Rat) / 155195159710204743452271531)
def q11EdgeS004G035082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G035082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G035082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G035082P02LogP1 : Rat := ((23267793375335038098969 : Rat) / 1567627875860653974265369)
def q11EdgeS004G035082P02LogP2 : Rat := ((541390208557285085144239235588510761438862961 : Rat) / 2457457157175385947316575446540524444923232706161)
def q11EdgeS004G035082P02LogP3 : Rat := ((12596955508140452558380903836303918137776697446938958692570346387209 : Rat) / 3852378343321411543806616598421738724569941050530004622784072273815238409)
def q11EdgeS004G035082P02LogP4 : Rat := ((293103357921700640633641445638271661442610241985472620433236471858299941498247340537687521 : Rat) / 6039095679352529551971446782179097953497236579315008360239955773922979872824938428693363367357921)
def q11EdgeS004G035082P02LogP5 : Rat := ((6819868369739000726708215200337004676099225025457243995528371024577875770271248523417951341563080172335194265849 : Rat) / 9467054731942658974835274267013773816546785691756604416197432676868847335663903497217381353006081957074420732460458137849)
def q11EdgeS004G035082P02LogP6 : Rat := ((158683288074070087321837763206649685095761428424792216127856906608466875383870252619930666252057897674180528996194671342658358558809681 : Rat) / 14840818900091823390204916508220621106542280936960127004639061571477501561772744601814411565327980730935675944474600092169650990427680977508851281)
theorem q11EdgeS004G035082P02LogH6_exact : hsum (q11EdgeS004G035082P02LogY ^ 2) 6 0 = q11EdgeS004G035082P02LogH6 := by
  have hBridge1 : q11EdgeS004G035082P02LogY = N3.frac (152537842437) (1252049470213) := rfl
  have hInt2 : (1252049470213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1252049470213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1567627875860653974265369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (152537842437 : Int) * (152537842437 : Int) * (1567627875860653974265369 : Int) = (23267793375335038098969 : Int) * 1252049470213 * 1252049470213 := rfl
  have hBridge6 : (q11EdgeS004G035082P02LogY * q11EdgeS004G035082P02LogY) = N3.frac (23267793375335038098969) (1567627875860653974265369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P02LogY ^ 2) = (q11EdgeS004G035082P02LogY * q11EdgeS004G035082P02LogY) := pow_two q11EdgeS004G035082P02LogY
  have hBridge8 : (q11EdgeS004G035082P02LogY ^ 2) = N3.frac (23267793375335038098969) (1567627875860653974265369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G035082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G035082P02LogH5_exact : hsum (q11EdgeS004G035082P02LogY ^ 2) 5 1 = q11EdgeS004G035082P02LogH5 := by
  have hBridge1 : q11EdgeS004G035082P02LogY = N3.frac (152537842437) (1252049470213) := rfl
  have hInt2 : (1252049470213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1252049470213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1567627875860653974265369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (152537842437 : Int) * (152537842437 : Int) * (1567627875860653974265369 : Int) = (23267793375335038098969 : Int) * 1252049470213 * 1252049470213 := rfl
  have hBridge6 : (q11EdgeS004G035082P02LogY * q11EdgeS004G035082P02LogY) = N3.frac (23267793375335038098969) (1567627875860653974265369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P02LogY ^ 2) = (q11EdgeS004G035082P02LogY * q11EdgeS004G035082P02LogY) := pow_two q11EdgeS004G035082P02LogY
  have hBridge8 : (q11EdgeS004G035082P02LogY ^ 2) = N3.frac (23267793375335038098969) (1567627875860653974265369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G035082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1567627875860653974265369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23267793375335038098969 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1567627875860653974265369 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G035082P02LogY ^ 2) * q11EdgeS004G035082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G035082P02LogY ^ 2) * q11EdgeS004G035082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G035082P02LogY ^ 2) * q11EdgeS004G035082P02LogH6)) = q11EdgeS004G035082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G035082P02LogY ^ 2) 5 0 q11EdgeS004G035082P02LogH6 q11EdgeS004G035082P02LogH5 q11EdgeS004G035082P02LogH6_exact hBridge32
theorem q11EdgeS004G035082P02LogH4_exact : hsum (q11EdgeS004G035082P02LogY ^ 2) 4 2 = q11EdgeS004G035082P02LogH4 := by
  have hBridge1 : q11EdgeS004G035082P02LogY = N3.frac (152537842437) (1252049470213) := rfl
  have hInt2 : (1252049470213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1252049470213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1567627875860653974265369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (152537842437 : Int) * (152537842437 : Int) * (1567627875860653974265369 : Int) = (23267793375335038098969 : Int) * 1252049470213 * 1252049470213 := rfl
  have hBridge6 : (q11EdgeS004G035082P02LogY * q11EdgeS004G035082P02LogY) = N3.frac (23267793375335038098969) (1567627875860653974265369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P02LogY ^ 2) = (q11EdgeS004G035082P02LogY * q11EdgeS004G035082P02LogY) := pow_two q11EdgeS004G035082P02LogY
  have hBridge8 : (q11EdgeS004G035082P02LogY ^ 2) = N3.frac (23267793375335038098969) (1567627875860653974265369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082P02LogH4 = N3.frac (17453316774845209059809780) (155195159710204743452271531) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G035082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1567627875860653974265369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17243906634467193716919059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23267793375335038098969 : Int) * (1 : Int) * (17243906634467193716919059 : Int) = (23267793375335038098969 : Int) * 1567627875860653974265369 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G035082P02LogY ^ 2) * q11EdgeS004G035082P02LogH5) = N3.frac (23267793375335038098969) (17243906634467193716919059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17243906634467193716919059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (155195159710204743452271531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17243906634467193716919059 + (23267793375335038098969 : Int) * 9) * (155195159710204743452271531 : Int) = (17453316774845209059809780 : Int) * 9 * 17243906634467193716919059 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G035082P02LogY ^ 2) * q11EdgeS004G035082P02LogH5)) = N3.frac (17453316774845209059809780) (155195159710204743452271531) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (155195159710204743452271531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (155195159710204743452271531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17453316774845209059809780 : Int) * 155195159710204743452271531 = (17453316774845209059809780 : Int) * 155195159710204743452271531 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G035082P02LogY ^ 2) * q11EdgeS004G035082P02LogH5)) = q11EdgeS004G035082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G035082P02LogY ^ 2) 4 1 q11EdgeS004G035082P02LogH5 q11EdgeS004G035082P02LogH4 q11EdgeS004G035082P02LogH5_exact hBridge32
theorem q11EdgeS004G035082P02LogH3_exact : hsum (q11EdgeS004G035082P02LogY ^ 2) 3 3 = q11EdgeS004G035082P02LogH3 := by
  have hBridge1 : q11EdgeS004G035082P02LogY = N3.frac (152537842437) (1252049470213) := rfl
  have hInt2 : (1252049470213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1252049470213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1567627875860653974265369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (152537842437 : Int) * (152537842437 : Int) * (1567627875860653974265369 : Int) = (23267793375335038098969 : Int) * 1252049470213 * 1252049470213 := rfl
  have hBridge6 : (q11EdgeS004G035082P02LogY * q11EdgeS004G035082P02LogY) = N3.frac (23267793375335038098969) (1567627875860653974265369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P02LogY ^ 2) = (q11EdgeS004G035082P02LogY * q11EdgeS004G035082P02LogY) := pow_two q11EdgeS004G035082P02LogY
  have hBridge8 : (q11EdgeS004G035082P02LogY ^ 2) = N3.frac (23267793375335038098969) (1567627875860653974265369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082P02LogH3 = N3.frac (27347884415486975502326436481302202762109301858631) (189224201102504717943376309383620382259088918374397) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G035082P02LogH4 = N3.frac (17453316774845209059809780) (155195159710204743452271531) := rfl
  have hInt19 : (1567627875860653974265369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (155195159710204743452271531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (27032028728929245420482329911945768894155559767771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23267793375335038098969 : Int) * (17453316774845209059809780 : Int) * (27032028728929245420482329911945768894155559767771 : Int) = (45122240936818583120586652765204838279106012980 : Int) * 1567627875860653974265369 * 155195159710204743452271531 := rfl
  have hBridge23 : ((q11EdgeS004G035082P02LogY ^ 2) * q11EdgeS004G035082P02LogH4) = N3.frac (45122240936818583120586652765204838279106012980) (27032028728929245420482329911945768894155559767771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (27032028728929245420482329911945768894155559767771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (189224201102504717943376309383620382259088918374397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 27032028728929245420482329911945768894155559767771 + (45122240936818583120586652765204838279106012980 : Int) * 7) * (189224201102504717943376309383620382259088918374397 : Int) = (27347884415486975502326436481302202762109301858631 : Int) * 7 * 27032028728929245420482329911945768894155559767771 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G035082P02LogY ^ 2) * q11EdgeS004G035082P02LogH4)) = N3.frac (27347884415486975502326436481302202762109301858631) (189224201102504717943376309383620382259088918374397) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (189224201102504717943376309383620382259088918374397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (189224201102504717943376309383620382259088918374397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (27347884415486975502326436481302202762109301858631 : Int) * 189224201102504717943376309383620382259088918374397 = (27347884415486975502326436481302202762109301858631 : Int) * 189224201102504717943376309383620382259088918374397 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G035082P02LogY ^ 2) * q11EdgeS004G035082P02LogH4)) = q11EdgeS004G035082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G035082P02LogY ^ 2) 3 2 q11EdgeS004G035082P02LogH4 q11EdgeS004G035082P02LogH3 q11EdgeS004G035082P02LogH4_exact hBridge32
theorem q11EdgeS004G035082P02LogH2_exact : hsum (q11EdgeS004G035082P02LogY ^ 2) 2 4 = q11EdgeS004G035082P02LogH2 := by
  have hBridge1 : q11EdgeS004G035082P02LogY = N3.frac (152537842437) (1252049470213) := rfl
  have hInt2 : (1252049470213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1252049470213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1567627875860653974265369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (152537842437 : Int) * (152537842437 : Int) * (1567627875860653974265369 : Int) = (23267793375335038098969 : Int) * 1252049470213 * 1252049470213 := rfl
  have hBridge6 : (q11EdgeS004G035082P02LogY * q11EdgeS004G035082P02LogY) = N3.frac (23267793375335038098969) (1567627875860653974265369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P02LogY ^ 2) = (q11EdgeS004G035082P02LogY * q11EdgeS004G035082P02LogY) := pow_two q11EdgeS004G035082P02LogY
  have hBridge8 : (q11EdgeS004G035082P02LogY ^ 2) = N3.frac (23267793375335038098969) (1567627875860653974265369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082P02LogH2 = N3.frac (299814757054909169769095513347782284931468866562506050203418227626897614688) (1483165662178743444365547390392369408959427304454051779771867825418866787465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G035082P02LogH3 = N3.frac (27347884415486975502326436481302202762109301858631) (189224201102504717943376309383620382259088918374397) := rfl
  have hInt19 : (1567627875860653974265369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (189224201102504717943376309383620382259088918374397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (296633132435748688873109478078473881791885460890810355954373565083773357493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23267793375335038098969 : Int) * (27347884415486975502326436481302202762109301858631 : Int) * (296633132435748688873109478078473881791885460890810355954373565083773357493 : Int) = (636324923832096179197207053861680627916681134339138849808932508624851439 : Int) * 1567627875860653974265369 * 189224201102504717943376309383620382259088918374397 := rfl
  have hBridge23 : ((q11EdgeS004G035082P02LogY ^ 2) * q11EdgeS004G035082P02LogH3) = N3.frac (636324923832096179197207053861680627916681134339138849808932508624851439) (296633132435748688873109478078473881791885460890810355954373565083773357493) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (296633132435748688873109478078473881791885460890810355954373565083773357493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1483165662178743444365547390392369408959427304454051779771867825418866787465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 296633132435748688873109478078473881791885460890810355954373565083773357493 + (636324923832096179197207053861680627916681134339138849808932508624851439 : Int) * 5) * (1483165662178743444365547390392369408959427304454051779771867825418866787465 : Int) = (299814757054909169769095513347782284931468866562506050203418227626897614688 : Int) * 5 * 296633132435748688873109478078473881791885460890810355954373565083773357493 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G035082P02LogY ^ 2) * q11EdgeS004G035082P02LogH3)) = N3.frac (299814757054909169769095513347782284931468866562506050203418227626897614688) (1483165662178743444365547390392369408959427304454051779771867825418866787465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1483165662178743444365547390392369408959427304454051779771867825418866787465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1483165662178743444365547390392369408959427304454051779771867825418866787465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (299814757054909169769095513347782284931468866562506050203418227626897614688 : Int) * 1483165662178743444365547390392369408959427304454051779771867825418866787465 = (299814757054909169769095513347782284931468866562506050203418227626897614688 : Int) * 1483165662178743444365547390392369408959427304454051779771867825418866787465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G035082P02LogY ^ 2) * q11EdgeS004G035082P02LogH3)) = q11EdgeS004G035082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G035082P02LogY ^ 2) 2 3 q11EdgeS004G035082P02LogH3 q11EdgeS004G035082P02LogH2 q11EdgeS004G035082P02LogH3_exact hBridge32
theorem q11EdgeS004G035082P02LogH1_exact : hsum (q11EdgeS004G035082P02LogY ^ 2) 1 5 = q11EdgeS004G035082P02LogH1 := by
  have hBridge1 : q11EdgeS004G035082P02LogY = N3.frac (152537842437) (1252049470213) := rfl
  have hInt2 : (1252049470213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1252049470213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1567627875860653974265369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (152537842437 : Int) * (152537842437 : Int) * (1567627875860653974265369 : Int) = (23267793375335038098969 : Int) * 1252049470213 * 1252049470213 := rfl
  have hBridge6 : (q11EdgeS004G035082P02LogY * q11EdgeS004G035082P02LogY) = N3.frac (23267793375335038098969) (1567627875860653974265369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P02LogY ^ 2) = (q11EdgeS004G035082P02LogY * q11EdgeS004G035082P02LogY) := pow_two q11EdgeS004G035082P02LogY
  have hBridge8 : (q11EdgeS004G035082P02LogY ^ 2) = N3.frac (23267793375335038098969) (1567627875860653974265369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082P02LogH1 = N3.frac (2345979920004813575882486931782765181793684348328630333857838242548359504266312819602053700948969601) (6975155509652171632527021033416858136289308249108834656077148918881041753112803885140834689298398755) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G035082P02LogH2 = N3.frac (299814757054909169769095513347782284931468866562506050203418227626897614688) (1483165662178743444365547390392369408959427304454051779771867825418866787465) := rfl
  have hInt19 : (1567627875860653974265369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1483165662178743444365547390392369408959427304454051779771867825418866787465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2325051836550723877509007011138952712096436083036278218692382972960347251037601295046944896432799585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23267793375335038098969 : Int) * (299814757054909169769095513347782284931468866562506050203418227626897614688 : Int) * (2325051836550723877509007011138952712096436083036278218692382972960347251037601295046944896432799585 : Int) = (6976027818029899457826640214604156565749421764117371721818423196004084409570508185036268172056672 : Int) * 1567627875860653974265369 * 1483165662178743444365547390392369408959427304454051779771867825418866787465 := rfl
  have hBridge23 : ((q11EdgeS004G035082P02LogY ^ 2) * q11EdgeS004G035082P02LogH2) = N3.frac (6976027818029899457826640214604156565749421764117371721818423196004084409570508185036268172056672) (2325051836550723877509007011138952712096436083036278218692382972960347251037601295046944896432799585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2325051836550723877509007011138952712096436083036278218692382972960347251037601295046944896432799585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6975155509652171632527021033416858136289308249108834656077148918881041753112803885140834689298398755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2325051836550723877509007011138952712096436083036278218692382972960347251037601295046944896432799585 + (6976027818029899457826640214604156565749421764117371721818423196004084409570508185036268172056672 : Int) * 3) * (6975155509652171632527021033416858136289308249108834656077148918881041753112803885140834689298398755 : Int) = (2345979920004813575882486931782765181793684348328630333857838242548359504266312819602053700948969601 : Int) * 3 * 2325051836550723877509007011138952712096436083036278218692382972960347251037601295046944896432799585 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G035082P02LogY ^ 2) * q11EdgeS004G035082P02LogH2)) = N3.frac (2345979920004813575882486931782765181793684348328630333857838242548359504266312819602053700948969601) (6975155509652171632527021033416858136289308249108834656077148918881041753112803885140834689298398755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6975155509652171632527021033416858136289308249108834656077148918881041753112803885140834689298398755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6975155509652171632527021033416858136289308249108834656077148918881041753112803885140834689298398755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2345979920004813575882486931782765181793684348328630333857838242548359504266312819602053700948969601 : Int) * 6975155509652171632527021033416858136289308249108834656077148918881041753112803885140834689298398755 = (2345979920004813575882486931782765181793684348328630333857838242548359504266312819602053700948969601 : Int) * 6975155509652171632527021033416858136289308249108834656077148918881041753112803885140834689298398755 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G035082P02LogY ^ 2) * q11EdgeS004G035082P02LogH2)) = q11EdgeS004G035082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G035082P02LogY ^ 2) 1 4 q11EdgeS004G035082P02LogH2 q11EdgeS004G035082P02LogH1 q11EdgeS004G035082P02LogH2_exact hBridge32
theorem q11EdgeS004G035082P02LogH0_exact : hsum (q11EdgeS004G035082P02LogY ^ 2) 0 6 = q11EdgeS004G035082P02LogH0 := by
  have hBridge1 : q11EdgeS004G035082P02LogY = N3.frac (152537842437) (1252049470213) := rfl
  have hInt2 : (1252049470213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1252049470213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1567627875860653974265369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (152537842437 : Int) * (152537842437 : Int) * (1567627875860653974265369 : Int) = (23267793375335038098969 : Int) * 1252049470213 * 1252049470213 := rfl
  have hBridge6 : (q11EdgeS004G035082P02LogY * q11EdgeS004G035082P02LogY) = N3.frac (23267793375335038098969) (1567627875860653974265369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P02LogY ^ 2) = (q11EdgeS004G035082P02LogY * q11EdgeS004G035082P02LogY) := pow_two q11EdgeS004G035082P02LogY
  have hBridge8 : (q11EdgeS004G035082P02LogY ^ 2) = N3.frac (23267793375335038098969) (1567627875860653974265369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082P02LogH0 = N3.frac (3663011330478376046625462742348186923398607238836115492535543554184946104334325949081349555551181957609078110991075853218988) (3644816071797923705311580592800302919370512491326292700236011580594506224230602846428691820907341553473651981997276383071865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G035082P02LogH1 = N3.frac (2345979920004813575882486931782765181793684348328630333857838242548359504266312819602053700948969601) (6975155509652171632527021033416858136289308249108834656077148918881041753112803885140834689298398755) := rfl
  have hInt19 : (1567627875860653974265369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6975155509652171632527021033416858136289308249108834656077148918881041753112803885140834689298398755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3644816071797923705311580592800302919370512491326292700236011580594506224230602846428691820907341553473651981997276383071865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23267793375335038098969 : Int) * (2345979920004813575882486931782765181793684348328630333857838242548359504266312819602053700948969601 : Int) * (3644816071797923705311580592800302919370512491326292700236011580594506224230602846428691820907341553473651981997276383071865 : Int) = (18195258680452341313882149547884004028094747509822792299531973590439880103723102652657734643840404135426128993799470147123 : Int) * 1567627875860653974265369 * 6975155509652171632527021033416858136289308249108834656077148918881041753112803885140834689298398755 := rfl
  have hBridge23 : ((q11EdgeS004G035082P02LogY ^ 2) * q11EdgeS004G035082P02LogH1) = N3.frac (18195258680452341313882149547884004028094747509822792299531973590439880103723102652657734643840404135426128993799470147123) (3644816071797923705311580592800302919370512491326292700236011580594506224230602846428691820907341553473651981997276383071865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3644816071797923705311580592800302919370512491326292700236011580594506224230602846428691820907341553473651981997276383071865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3644816071797923705311580592800302919370512491326292700236011580594506224230602846428691820907341553473651981997276383071865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3644816071797923705311580592800302919370512491326292700236011580594506224230602846428691820907341553473651981997276383071865 + (18195258680452341313882149547884004028094747509822792299531973590439880103723102652657734643840404135426128993799470147123 : Int) * 1) * (3644816071797923705311580592800302919370512491326292700236011580594506224230602846428691820907341553473651981997276383071865 : Int) = (3663011330478376046625462742348186923398607238836115492535543554184946104334325949081349555551181957609078110991075853218988 : Int) * 1 * 3644816071797923705311580592800302919370512491326292700236011580594506224230602846428691820907341553473651981997276383071865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G035082P02LogY ^ 2) * q11EdgeS004G035082P02LogH1)) = N3.frac (3663011330478376046625462742348186923398607238836115492535543554184946104334325949081349555551181957609078110991075853218988) (3644816071797923705311580592800302919370512491326292700236011580594506224230602846428691820907341553473651981997276383071865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3644816071797923705311580592800302919370512491326292700236011580594506224230602846428691820907341553473651981997276383071865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3644816071797923705311580592800302919370512491326292700236011580594506224230602846428691820907341553473651981997276383071865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3663011330478376046625462742348186923398607238836115492535543554184946104334325949081349555551181957609078110991075853218988 : Int) * 3644816071797923705311580592800302919370512491326292700236011580594506224230602846428691820907341553473651981997276383071865 = (3663011330478376046625462742348186923398607238836115492535543554184946104334325949081349555551181957609078110991075853218988 : Int) * 3644816071797923705311580592800302919370512491326292700236011580594506224230602846428691820907341553473651981997276383071865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G035082P02LogY ^ 2) * q11EdgeS004G035082P02LogH1)) = q11EdgeS004G035082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G035082P02LogY ^ 2) 0 5 q11EdgeS004G035082P02LogH1 q11EdgeS004G035082P02LogH0 q11EdgeS004G035082P02LogH1_exact hBridge32
theorem q11EdgeS004G035082P02LogP0_exact : (q11EdgeS004G035082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G035082P02LogP0 := by
  have hBridge1 : q11EdgeS004G035082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G035082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G035082P02LogP1_exact : (q11EdgeS004G035082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G035082P02LogP1 := by
  have hBridge1 : q11EdgeS004G035082P02LogP1 = N3.frac (23267793375335038098969) (1567627875860653974265369) := rfl
  have hBridge2 : q11EdgeS004G035082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G035082P02LogY = N3.frac (152537842437) (1252049470213) := rfl
  have hInt4 : (1252049470213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1252049470213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1567627875860653974265369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (152537842437 : Int) * (152537842437 : Int) * (1567627875860653974265369 : Int) = (23267793375335038098969 : Int) * 1252049470213 * 1252049470213 := rfl
  have hBridge8 : (q11EdgeS004G035082P02LogY * q11EdgeS004G035082P02LogY) = N3.frac (23267793375335038098969) (1567627875860653974265369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082P02LogY ^ 2) = (q11EdgeS004G035082P02LogY * q11EdgeS004G035082P02LogY) := pow_two q11EdgeS004G035082P02LogY
  have hBridge10 : (q11EdgeS004G035082P02LogY ^ 2) = N3.frac (23267793375335038098969) (1567627875860653974265369) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1567627875860653974265369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1567627875860653974265369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (23267793375335038098969 : Int) * (1567627875860653974265369 : Int) = (23267793375335038098969 : Int) * 1 * 1567627875860653974265369 := rfl
  have hBridge15 : (q11EdgeS004G035082P02LogP0 * (q11EdgeS004G035082P02LogY ^ 2)) = N3.frac (23267793375335038098969) (1567627875860653974265369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1567627875860653974265369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1567627875860653974265369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23267793375335038098969 : Int) * 1567627875860653974265369 = (23267793375335038098969 : Int) * 1567627875860653974265369 := rfl
  have hBridge19 : (q11EdgeS004G035082P02LogP0 * (q11EdgeS004G035082P02LogY ^ 2)) = q11EdgeS004G035082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082P02LogY ^ 2) 0 q11EdgeS004G035082P02LogP0 q11EdgeS004G035082P02LogP1 q11EdgeS004G035082P02LogP0_exact hBridge19
theorem q11EdgeS004G035082P02LogP2_exact : (q11EdgeS004G035082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G035082P02LogP2 := by
  have hBridge1 : q11EdgeS004G035082P02LogP2 = N3.frac (541390208557285085144239235588510761438862961) (2457457157175385947316575446540524444923232706161) := rfl
  have hBridge2 : q11EdgeS004G035082P02LogP1 = N3.frac (23267793375335038098969) (1567627875860653974265369) := rfl
  have hBridge3 : q11EdgeS004G035082P02LogY = N3.frac (152537842437) (1252049470213) := rfl
  have hInt4 : (1252049470213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1252049470213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1567627875860653974265369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (152537842437 : Int) * (152537842437 : Int) * (1567627875860653974265369 : Int) = (23267793375335038098969 : Int) * 1252049470213 * 1252049470213 := rfl
  have hBridge8 : (q11EdgeS004G035082P02LogY * q11EdgeS004G035082P02LogY) = N3.frac (23267793375335038098969) (1567627875860653974265369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082P02LogY ^ 2) = (q11EdgeS004G035082P02LogY * q11EdgeS004G035082P02LogY) := pow_two q11EdgeS004G035082P02LogY
  have hBridge10 : (q11EdgeS004G035082P02LogY ^ 2) = N3.frac (23267793375335038098969) (1567627875860653974265369) := hBridge9.trans hBridge8
  have hInt11 : (1567627875860653974265369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1567627875860653974265369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2457457157175385947316575446540524444923232706161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23267793375335038098969 : Int) * (23267793375335038098969 : Int) * (2457457157175385947316575446540524444923232706161 : Int) = (541390208557285085144239235588510761438862961 : Int) * 1567627875860653974265369 * 1567627875860653974265369 := rfl
  have hBridge15 : (q11EdgeS004G035082P02LogP1 * (q11EdgeS004G035082P02LogY ^ 2)) = N3.frac (541390208557285085144239235588510761438862961) (2457457157175385947316575446540524444923232706161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2457457157175385947316575446540524444923232706161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2457457157175385947316575446540524444923232706161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (541390208557285085144239235588510761438862961 : Int) * 2457457157175385947316575446540524444923232706161 = (541390208557285085144239235588510761438862961 : Int) * 2457457157175385947316575446540524444923232706161 := rfl
  have hBridge19 : (q11EdgeS004G035082P02LogP1 * (q11EdgeS004G035082P02LogY ^ 2)) = q11EdgeS004G035082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082P02LogY ^ 2) 1 q11EdgeS004G035082P02LogP1 q11EdgeS004G035082P02LogP2 q11EdgeS004G035082P02LogP1_exact hBridge19
theorem q11EdgeS004G035082P02LogP3_exact : (q11EdgeS004G035082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G035082P02LogP3 := by
  have hBridge1 : q11EdgeS004G035082P02LogP3 = N3.frac (12596955508140452558380903836303918137776697446938958692570346387209) (3852378343321411543806616598421738724569941050530004622784072273815238409) := rfl
  have hBridge2 : q11EdgeS004G035082P02LogP2 = N3.frac (541390208557285085144239235588510761438862961) (2457457157175385947316575446540524444923232706161) := rfl
  have hBridge3 : q11EdgeS004G035082P02LogY = N3.frac (152537842437) (1252049470213) := rfl
  have hInt4 : (1252049470213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1252049470213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1567627875860653974265369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (152537842437 : Int) * (152537842437 : Int) * (1567627875860653974265369 : Int) = (23267793375335038098969 : Int) * 1252049470213 * 1252049470213 := rfl
  have hBridge8 : (q11EdgeS004G035082P02LogY * q11EdgeS004G035082P02LogY) = N3.frac (23267793375335038098969) (1567627875860653974265369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082P02LogY ^ 2) = (q11EdgeS004G035082P02LogY * q11EdgeS004G035082P02LogY) := pow_two q11EdgeS004G035082P02LogY
  have hBridge10 : (q11EdgeS004G035082P02LogY ^ 2) = N3.frac (23267793375335038098969) (1567627875860653974265369) := hBridge9.trans hBridge8
  have hInt11 : (2457457157175385947316575446540524444923232706161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1567627875860653974265369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3852378343321411543806616598421738724569941050530004622784072273815238409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (541390208557285085144239235588510761438862961 : Int) * (23267793375335038098969 : Int) * (3852378343321411543806616598421738724569941050530004622784072273815238409 : Int) = (12596955508140452558380903836303918137776697446938958692570346387209 : Int) * 2457457157175385947316575446540524444923232706161 * 1567627875860653974265369 := rfl
  have hBridge15 : (q11EdgeS004G035082P02LogP2 * (q11EdgeS004G035082P02LogY ^ 2)) = N3.frac (12596955508140452558380903836303918137776697446938958692570346387209) (3852378343321411543806616598421738724569941050530004622784072273815238409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3852378343321411543806616598421738724569941050530004622784072273815238409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3852378343321411543806616598421738724569941050530004622784072273815238409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12596955508140452558380903836303918137776697446938958692570346387209 : Int) * 3852378343321411543806616598421738724569941050530004622784072273815238409 = (12596955508140452558380903836303918137776697446938958692570346387209 : Int) * 3852378343321411543806616598421738724569941050530004622784072273815238409 := rfl
  have hBridge19 : (q11EdgeS004G035082P02LogP2 * (q11EdgeS004G035082P02LogY ^ 2)) = q11EdgeS004G035082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082P02LogY ^ 2) 2 q11EdgeS004G035082P02LogP2 q11EdgeS004G035082P02LogP3 q11EdgeS004G035082P02LogP2_exact hBridge19
theorem q11EdgeS004G035082P02LogP4_exact : (q11EdgeS004G035082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G035082P02LogP4 := by
  have hBridge1 : q11EdgeS004G035082P02LogP4 = N3.frac (293103357921700640633641445638271661442610241985472620433236471858299941498247340537687521) (6039095679352529551971446782179097953497236579315008360239955773922979872824938428693363367357921) := rfl
  have hBridge2 : q11EdgeS004G035082P02LogP3 = N3.frac (12596955508140452558380903836303918137776697446938958692570346387209) (3852378343321411543806616598421738724569941050530004622784072273815238409) := rfl
  have hBridge3 : q11EdgeS004G035082P02LogY = N3.frac (152537842437) (1252049470213) := rfl
  have hInt4 : (1252049470213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1252049470213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1567627875860653974265369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (152537842437 : Int) * (152537842437 : Int) * (1567627875860653974265369 : Int) = (23267793375335038098969 : Int) * 1252049470213 * 1252049470213 := rfl
  have hBridge8 : (q11EdgeS004G035082P02LogY * q11EdgeS004G035082P02LogY) = N3.frac (23267793375335038098969) (1567627875860653974265369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082P02LogY ^ 2) = (q11EdgeS004G035082P02LogY * q11EdgeS004G035082P02LogY) := pow_two q11EdgeS004G035082P02LogY
  have hBridge10 : (q11EdgeS004G035082P02LogY ^ 2) = N3.frac (23267793375335038098969) (1567627875860653974265369) := hBridge9.trans hBridge8
  have hInt11 : (3852378343321411543806616598421738724569941050530004622784072273815238409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1567627875860653974265369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6039095679352529551971446782179097953497236579315008360239955773922979872824938428693363367357921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12596955508140452558380903836303918137776697446938958692570346387209 : Int) * (23267793375335038098969 : Int) * (6039095679352529551971446782179097953497236579315008360239955773922979872824938428693363367357921 : Int) = (293103357921700640633641445638271661442610241985472620433236471858299941498247340537687521 : Int) * 3852378343321411543806616598421738724569941050530004622784072273815238409 * 1567627875860653974265369 := rfl
  have hBridge15 : (q11EdgeS004G035082P02LogP3 * (q11EdgeS004G035082P02LogY ^ 2)) = N3.frac (293103357921700640633641445638271661442610241985472620433236471858299941498247340537687521) (6039095679352529551971446782179097953497236579315008360239955773922979872824938428693363367357921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6039095679352529551971446782179097953497236579315008360239955773922979872824938428693363367357921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6039095679352529551971446782179097953497236579315008360239955773922979872824938428693363367357921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (293103357921700640633641445638271661442610241985472620433236471858299941498247340537687521 : Int) * 6039095679352529551971446782179097953497236579315008360239955773922979872824938428693363367357921 = (293103357921700640633641445638271661442610241985472620433236471858299941498247340537687521 : Int) * 6039095679352529551971446782179097953497236579315008360239955773922979872824938428693363367357921 := rfl
  have hBridge19 : (q11EdgeS004G035082P02LogP3 * (q11EdgeS004G035082P02LogY ^ 2)) = q11EdgeS004G035082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082P02LogY ^ 2) 3 q11EdgeS004G035082P02LogP3 q11EdgeS004G035082P02LogP4 q11EdgeS004G035082P02LogP3_exact hBridge19
theorem q11EdgeS004G035082P02LogP5_exact : (q11EdgeS004G035082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G035082P02LogP5 := by
  have hBridge1 : q11EdgeS004G035082P02LogP5 = N3.frac (6819868369739000726708215200337004676099225025457243995528371024577875770271248523417951341563080172335194265849) (9467054731942658974835274267013773816546785691756604416197432676868847335663903497217381353006081957074420732460458137849) := rfl
  have hBridge2 : q11EdgeS004G035082P02LogP4 = N3.frac (293103357921700640633641445638271661442610241985472620433236471858299941498247340537687521) (6039095679352529551971446782179097953497236579315008360239955773922979872824938428693363367357921) := rfl
  have hBridge3 : q11EdgeS004G035082P02LogY = N3.frac (152537842437) (1252049470213) := rfl
  have hInt4 : (1252049470213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1252049470213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1567627875860653974265369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (152537842437 : Int) * (152537842437 : Int) * (1567627875860653974265369 : Int) = (23267793375335038098969 : Int) * 1252049470213 * 1252049470213 := rfl
  have hBridge8 : (q11EdgeS004G035082P02LogY * q11EdgeS004G035082P02LogY) = N3.frac (23267793375335038098969) (1567627875860653974265369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082P02LogY ^ 2) = (q11EdgeS004G035082P02LogY * q11EdgeS004G035082P02LogY) := pow_two q11EdgeS004G035082P02LogY
  have hBridge10 : (q11EdgeS004G035082P02LogY ^ 2) = N3.frac (23267793375335038098969) (1567627875860653974265369) := hBridge9.trans hBridge8
  have hInt11 : (6039095679352529551971446782179097953497236579315008360239955773922979872824938428693363367357921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1567627875860653974265369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9467054731942658974835274267013773816546785691756604416197432676868847335663903497217381353006081957074420732460458137849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (293103357921700640633641445638271661442610241985472620433236471858299941498247340537687521 : Int) * (23267793375335038098969 : Int) * (9467054731942658974835274267013773816546785691756604416197432676868847335663903497217381353006081957074420732460458137849 : Int) = (6819868369739000726708215200337004676099225025457243995528371024577875770271248523417951341563080172335194265849 : Int) * 6039095679352529551971446782179097953497236579315008360239955773922979872824938428693363367357921 * 1567627875860653974265369 := rfl
  have hBridge15 : (q11EdgeS004G035082P02LogP4 * (q11EdgeS004G035082P02LogY ^ 2)) = N3.frac (6819868369739000726708215200337004676099225025457243995528371024577875770271248523417951341563080172335194265849) (9467054731942658974835274267013773816546785691756604416197432676868847335663903497217381353006081957074420732460458137849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9467054731942658974835274267013773816546785691756604416197432676868847335663903497217381353006081957074420732460458137849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9467054731942658974835274267013773816546785691756604416197432676868847335663903497217381353006081957074420732460458137849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6819868369739000726708215200337004676099225025457243995528371024577875770271248523417951341563080172335194265849 : Int) * 9467054731942658974835274267013773816546785691756604416197432676868847335663903497217381353006081957074420732460458137849 = (6819868369739000726708215200337004676099225025457243995528371024577875770271248523417951341563080172335194265849 : Int) * 9467054731942658974835274267013773816546785691756604416197432676868847335663903497217381353006081957074420732460458137849 := rfl
  have hBridge19 : (q11EdgeS004G035082P02LogP4 * (q11EdgeS004G035082P02LogY ^ 2)) = q11EdgeS004G035082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082P02LogY ^ 2) 4 q11EdgeS004G035082P02LogP4 q11EdgeS004G035082P02LogP5 q11EdgeS004G035082P02LogP4_exact hBridge19
theorem q11EdgeS004G035082P02LogP6_exact : (q11EdgeS004G035082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G035082P02LogP6 := by
  have hBridge1 : q11EdgeS004G035082P02LogP6 = N3.frac (158683288074070087321837763206649685095761428424792216127856906608466875383870252619930666252057897674180528996194671342658358558809681) (14840818900091823390204916508220621106542280936960127004639061571477501561772744601814411565327980730935675944474600092169650990427680977508851281) := rfl
  have hBridge2 : q11EdgeS004G035082P02LogP5 = N3.frac (6819868369739000726708215200337004676099225025457243995528371024577875770271248523417951341563080172335194265849) (9467054731942658974835274267013773816546785691756604416197432676868847335663903497217381353006081957074420732460458137849) := rfl
  have hBridge3 : q11EdgeS004G035082P02LogY = N3.frac (152537842437) (1252049470213) := rfl
  have hInt4 : (1252049470213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1252049470213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1567627875860653974265369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (152537842437 : Int) * (152537842437 : Int) * (1567627875860653974265369 : Int) = (23267793375335038098969 : Int) * 1252049470213 * 1252049470213 := rfl
  have hBridge8 : (q11EdgeS004G035082P02LogY * q11EdgeS004G035082P02LogY) = N3.frac (23267793375335038098969) (1567627875860653974265369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082P02LogY ^ 2) = (q11EdgeS004G035082P02LogY * q11EdgeS004G035082P02LogY) := pow_two q11EdgeS004G035082P02LogY
  have hBridge10 : (q11EdgeS004G035082P02LogY ^ 2) = N3.frac (23267793375335038098969) (1567627875860653974265369) := hBridge9.trans hBridge8
  have hInt11 : (9467054731942658974835274267013773816546785691756604416197432676868847335663903497217381353006081957074420732460458137849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1567627875860653974265369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14840818900091823390204916508220621106542280936960127004639061571477501561772744601814411565327980730935675944474600092169650990427680977508851281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6819868369739000726708215200337004676099225025457243995528371024577875770271248523417951341563080172335194265849 : Int) * (23267793375335038098969 : Int) * (14840818900091823390204916508220621106542280936960127004639061571477501561772744601814411565327980730935675944474600092169650990427680977508851281 : Int) = (158683288074070087321837763206649685095761428424792216127856906608466875383870252619930666252057897674180528996194671342658358558809681 : Int) * 9467054731942658974835274267013773816546785691756604416197432676868847335663903497217381353006081957074420732460458137849 * 1567627875860653974265369 := rfl
  have hBridge15 : (q11EdgeS004G035082P02LogP5 * (q11EdgeS004G035082P02LogY ^ 2)) = N3.frac (158683288074070087321837763206649685095761428424792216127856906608466875383870252619930666252057897674180528996194671342658358558809681) (14840818900091823390204916508220621106542280936960127004639061571477501561772744601814411565327980730935675944474600092169650990427680977508851281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14840818900091823390204916508220621106542280936960127004639061571477501561772744601814411565327980730935675944474600092169650990427680977508851281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14840818900091823390204916508220621106542280936960127004639061571477501561772744601814411565327980730935675944474600092169650990427680977508851281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (158683288074070087321837763206649685095761428424792216127856906608466875383870252619930666252057897674180528996194671342658358558809681 : Int) * 14840818900091823390204916508220621106542280936960127004639061571477501561772744601814411565327980730935675944474600092169650990427680977508851281 = (158683288074070087321837763206649685095761428424792216127856906608466875383870252619930666252057897674180528996194671342658358558809681 : Int) * 14840818900091823390204916508220621106542280936960127004639061571477501561772744601814411565327980730935675944474600092169650990427680977508851281 := rfl
  have hBridge19 : (q11EdgeS004G035082P02LogP5 * (q11EdgeS004G035082P02LogY ^ 2)) = q11EdgeS004G035082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082P02LogY ^ 2) 5 q11EdgeS004G035082P02LogP5 q11EdgeS004G035082P02LogP6 q11EdgeS004G035082P02LogP5_exact hBridge19
def q11EdgeS004G035082P02LogPositive : QI := ⟨((64460560095 : Rat) / 68719476736), ((128921120191 : Rat) / 137438953472)⟩
theorem q11EdgeS004G035082P02LogPositive_exact : logPos q11EdgeS004G035082P02LogArgument q11EdgeS004G035082P02LogK = q11EdgeS004G035082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G035082P02LogArgument q11EdgeS004G035082P02LogK q11EdgeS004G035082P02LogDown q11EdgeS004G035082P02LogUp q11EdgeS004G035082P02LogY q11EdgeS004G035082P02LogH0 q11EdgeS004G035082P02LogP6 q11EdgeS004G035082P02LogPositive
    q11EdgeS004G035082P02LogDown_exact q11EdgeS004G035082P02LogUp_exact q11EdgeS004G035082P02LogY_exact q11EdgeS004G035082P02LogH0_exact q11EdgeS004G035082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G035082P02LogDown = N3.frac (702293656325) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G035082P02LogUp = N3.frac (1404587312651) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G035082P02LogY = N3.frac (152537842437) (1252049470213) := rfl
  have hBridge7 : q11EdgeS004G035082P02LogH0 = N3.frac (3663011330478376046625462742348186923398607238836115492535543554184946104334325949081349555551181957609078110991075853218988) (3644816071797923705311580592800302919370512491326292700236011580594506224230602846428691820907341553473651981997276383071865) := rfl
  have hBridge8 : q11EdgeS004G035082P02LogP6 = N3.frac (158683288074070087321837763206649685095761428424792216127856906608466875383870252619930666252057897674180528996194671342658358558809681) (14840818900091823390204916508220621106542280936960127004639061571477501561772744601814411565327980730935675944474600092169650990427680977508851281) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (702293656325 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 702293656324 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G035082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1252049470213 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1252049470212 rfl
  have hInt15 : (0 : Int) * 1252049470213 ≤ (152537842437 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 152537842437 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G035082P02LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1252049470213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3644816071797923705311580592800302919370512491326292700236011580594506224230602846428691820907341553473651981997276383071865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4563490031718418145628758415309271752303767420219383533047867519547484269626257277412653393449683268988926373914027309034065414755857245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (152537842437 : Int) * (3663011330478376046625462742348186923398607238836115492535543554184946104334325949081349555551181957609078110991075853218988 : Int) * (4563490031718418145628758415309271752303767420219383533047867519547484269626257277412653393449683268988926373914027309034065414755857245 : Int) = (558747845173456261235789801344521664314000539542831012265521392290414280820286374391571383399986172138890770135182326411433330800593756 : Int) * 1252049470213 * 3644816071797923705311580592800302919370512491326292700236011580594506224230602846428691820907341553473651981997276383071865 := rfl
  have hBridge21 : (q11EdgeS004G035082P02LogY * q11EdgeS004G035082P02LogH0) = N3.frac (558747845173456261235789801344521664314000539542831012265521392290414280820286374391571383399986172138890770135182326411433330800593756) (4563490031718418145628758415309271752303767420219383533047867519547484269626257277412653393449683268988926373914027309034065414755857245) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (4563490031718418145628758415309271752303767420219383533047867519547484269626257277412653393449683268988926373914027309034065414755857245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4563490031718418145628758415309271752303767420219383533047867519547484269626257277412653393449683268988926373914027309034065414755857245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (558747845173456261235789801344521664314000539542831012265521392290414280820286374391571383399986172138890770135182326411433330800593756 : Int) * (4563490031718418145628758415309271752303767420219383533047867519547484269626257277412653393449683268988926373914027309034065414755857245 : Int) = (1117495690346912522471579602689043328628001079085662024531042784580828561640572748783142766799972344277781540270364652822866661601187512 : Int) * 1 * 4563490031718418145628758415309271752303767420219383533047867519547484269626257277412653393449683268988926373914027309034065414755857245 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G035082P02LogY * q11EdgeS004G035082P02LogH0)) = N3.frac (1117495690346912522471579602689043328628001079085662024531042784580828561640572748783142766799972344277781540270364652822866661601187512) (4563490031718418145628758415309271752303767420219383533047867519547484269626257277412653393449683268988926373914027309034065414755857245) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1252049470213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (14840818900091823390204916508220621106542280936960127004639061571477501561772744601814411565327980730935675944474600092169650990427680977508851281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (18581439441387044852759227287625526515768068675405536266863531633853893062066444971804689638917238313753085566060471450036052492282088702180135214894256392853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (152537842437 : Int) * (158683288074070087321837763206649685095761428424792216127856906608466875383870252619930666252057897674180528996194671342658358558809681 : Int) * (18581439441387044852759227287625526515768068675405536266863531633853893062066444971804689638917238313753085566060471450036052492282088702180135214894256392853 : Int) = (24205206393627584165193320033292445535792924025603008168175087066724544287438514485390370414620840922425618295114852549845419934564761518648232597 : Int) * 1252049470213 * 14840818900091823390204916508220621106542280936960127004639061571477501561772744601814411565327980730935675944474600092169650990427680977508851281 := rfl
  have hBridge31 : (q11EdgeS004G035082P02LogY * q11EdgeS004G035082P02LogP6) = N3.frac (24205206393627584165193320033292445535792924025603008168175087066724544287438514485390370414620840922425618295114852549845419934564761518648232597) (18581439441387044852759227287625526515768068675405536266863531633853893062066444971804689638917238313753085566060471450036052492282088702180135214894256392853) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1252049470213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1252049470213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1567627875860653974265369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (152537842437 : Int) * (152537842437 : Int) * (1567627875860653974265369 : Int) = (23267793375335038098969 : Int) * 1252049470213 * 1252049470213 := rfl
  have hBridge36 : (q11EdgeS004G035082P02LogY * q11EdgeS004G035082P02LogY) = N3.frac (23267793375335038098969) (1567627875860653974265369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G035082P02LogY ^ 2) = (q11EdgeS004G035082P02LogY * q11EdgeS004G035082P02LogY) := pow_two q11EdgeS004G035082P02LogY
  have hBridge38 : (q11EdgeS004G035082P02LogY ^ 2) = N3.frac (23267793375335038098969) (1567627875860653974265369) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1567627875860653974265369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1567627875860653974265369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1567627875860653974265369 - (23267793375335038098969 : Int) * 1) * (1567627875860653974265369 : Int) = (1544360082485318936166400 : Int) * 1 * 1567627875860653974265369 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G035082P02LogY ^ 2)) = N3.frac (1544360082485318936166400) (1567627875860653974265369) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (18581439441387044852759227287625526515768068675405536266863531633853893062066444971804689638917238313753085566060471450036052492282088702180135214894256392853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1567627875860653974265369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (18305641147546979157644340195176113878700512259920307490501136088240796704126301872110534609214301571368887195383284975221142447897064062170062111497833676800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1544360082485318936166400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (24205206393627584165193320033292445535792924025603008168175087066724544287438514485390370414620840922425618295114852549845419934564761518648232597 : Int) * 1567627875860653974265369 * (18305641147546979157644340195176113878700512259920307490501136088240796704126301872110534609214301571368887195383284975221142447897064062170062111497833676800 : Int) = (24205206393627584165193320033292445535792924025603008168175087066724544287438514485390370414620840922425618295114852549845419934564761518648232597 : Int) * 18581439441387044852759227287625526515768068675405536266863531633853893062066444971804689638917238313753085566060471450036052492282088702180135214894256392853 * (1544360082485318936166400 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G035082P02LogY * q11EdgeS004G035082P02LogP6) / ((1 : Rat) - (q11EdgeS004G035082P02LogY ^ 2))) = N3.frac (24205206393627584165193320033292445535792924025603008168175087066724544287438514485390370414620840922425618295114852549845419934564761518648232597) (18305641147546979157644340195176113878700512259920307490501136088240796704126301872110534609214301571368887195383284975221142447897064062170062111497833676800) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (18305641147546979157644340195176113878700512259920307490501136088240796704126301872110534609214301571368887195383284975221142447897064062170062111497833676800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (9152820573773489578822170097588056939350256129960153745250568044120398352063150936055267304607150785684443597691642487610571223948532031085031055748916838400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (24205206393627584165193320033292445535792924025603008168175087066724544287438514485390370414620840922425618295114852549845419934564761518648232597 : Int) * (9152820573773489578822170097588056939350256129960153745250568044120398352063150936055267304607150785684443597691642487610571223948532031085031055748916838400 : Int) = (24205206393627584165193320033292445535792924025603008168175087066724544287438514485390370414620840922425618295114852549845419934564761518648232597 : Int) * 1 * 18305641147546979157644340195176113878700512259920307490501136088240796704126301872110534609214301571368887195383284975221142447897064062170062111497833676800 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G035082P02LogY * q11EdgeS004G035082P02LogP6) / ((1 : Rat) - (q11EdgeS004G035082P02LogY ^ 2)))) = N3.frac (24205206393627584165193320033292445535792924025603008168175087066724544287438514485390370414620840922425618295114852549845419934564761518648232597) (9152820573773489578822170097588056939350256129960153745250568044120398352063150936055267304607150785684443597691642487610571223948532031085031055748916838400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS004G035082P02LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G035082P02LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS004G035082P02LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G035082P02LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1404587312651 : Int) * 549755813888 - (702293656325 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS004G035082P02LogUp - q11EdgeS004G035082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1404587312650 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (702293656325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1404587312650 : Int) = (1 : Int) * 1099511627776 * (702293656325 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G035082P02LogUp - q11EdgeS004G035082P02LogDown) / q11EdgeS004G035082P02LogDown) = N3.frac (1) (1404587312650) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (4563490031718418145628758415309271752303767420219383533047867519547484269626257277412653393449683268988926373914027309034065414755857245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (9152820573773489578822170097588056939350256129960153745250568044120398352063150936055267304607150785684443597691642487610571223948532031085031055748916838400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (704767184180558697569307097514280384329969722006931838384293739397270673108862622076255582454750610497702157022256471546013984244036966393547391292666596556800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((1117495690346912522471579602689043328628001079085662024531042784580828561640572748783142766799972344277781540270364652822866661601187512 : Int) * 9152820573773489578822170097588056939350256129960153745250568044120398352063150936055267304607150785684443597691642487610571223948532031085031055748916838400 - (24205206393627584165193320033292445535792924025603008168175087066724544287438514485390370414620840922425618295114852549845419934564761518648232597 : Int) * 4563490031718418145628758415309271752303767420219383533047867519547484269626257277412653393449683268988926373914027309034065414755857245) * (704767184180558697569307097514280384329969722006931838384293739397270673108862622076255582454750610497702157022256471546013984244036966393547391292666596556800 : Int) = (172581573650250824233764261723588886583147760392535757112173765621212766010700952862443516092618302970428254214959295496846282646308694688796650978140569489711 : Int) * 4563490031718418145628758415309271752303767420219383533047867519547484269626257277412653393449683268988926373914027309034065414755857245 * 9152820573773489578822170097588056939350256129960153745250568044120398352063150936055267304607150785684443597691642487610571223948532031085031055748916838400 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G035082P02LogY * q11EdgeS004G035082P02LogH0)) - ((2 : Rat) * ((q11EdgeS004G035082P02LogY * q11EdgeS004G035082P02LogP6) / ((1 : Rat) - (q11EdgeS004G035082P02LogY ^ 2))))) = N3.frac (172581573650250824233764261723588886583147760392535757112173765621212766010700952862443516092618302970428254214959295496846282646308694688796650978140569489711) (704767184180558697569307097514280384329969722006931838384293739397270673108862622076255582454750610497702157022256471546013984244036966393547391292666596556800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G035082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (704767184180558697569307097514280384329969722006931838384293739397270673108862622076255582454750610497702157022256471546013984244036966393547391292666596556800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (13442367251979040099512235594068153082465547981394421355901598728127873861481907311940299653143894395784419193692330771370200810318698242064426256039936000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((172581573650250824233764261723588886583147760392535757112173765621212766010700952862443516092618302970428254214959295496846282646308694688796650978140569489711 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 704767184180558697569307097514280384329969722006931838384293739397270673108862622076255582454750610497702157022256471546013984244036966393547391292666596556800) * (13442367251979040099512235594068153082465547981394421355901598728127873861481907311940299653143894395784419193692330771370200810318698242064426256039936000000000000000000000 : Int) = (12609271246264968400789892166633101143469054871878873358838570591716915665295249986672358708836002985507732159262829755154644687290016298690319775265310290963745094986299187 : Int) * 704767184180558697569307097514280384329969722006931838384293739397270673108862622076255582454750610497702157022256471546013984244036966393547391292666596556800 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G035082P02LogY * q11EdgeS004G035082P02LogH0)) - ((2 : Rat) * ((q11EdgeS004G035082P02LogY * q11EdgeS004G035082P02LogP6) / ((1 : Rat) - (q11EdgeS004G035082P02LogY ^ 2))))) + ((q11EdgeS004G035082P02LogK : Rat) * L2.lo)) = N3.frac (12609271246264968400789892166633101143469054871878873358838570591716915665295249986672358708836002985507732159262829755154644687290016298690319775265310290963745094986299187) (13442367251979040099512235594068153082465547981394421355901598728127873861481907311940299653143894395784419193692330771370200810318698242064426256039936000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (4563490031718418145628758415309271752303767420219383533047867519547484269626257277412653393449683268988926373914027309034065414755857245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (9152820573773489578822170097588056939350256129960153745250568044120398352063150936055267304607150785684443597691642487610571223948532031085031055748916838400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (704767184180558697569307097514280384329969722006931838384293739397270673108862622076255582454750610497702157022256471546013984244036966393547391292666596556800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((1117495690346912522471579602689043328628001079085662024531042784580828561640572748783142766799972344277781540270364652822866661601187512 : Int) * 9152820573773489578822170097588056939350256129960153745250568044120398352063150936055267304607150785684443597691642487610571223948532031085031055748916838400 + (24205206393627584165193320033292445535792924025603008168175087066724544287438514485390370414620840922425618295114852549845419934564761518648232597 : Int) * 4563490031718418145628758415309271752303767420219383533047867519547484269626257277412653393449683268988926373914027309034065414755857245) * (704767184180558697569307097514280384329969722006931838384293739397270673108862622076255582454750610497702157022256471546013984244036966393547391292666596556800 : Int) = (172581573653978426018382909685028657868274797005047867412116628879111729418976532682709047323368420014279863717012840714293969938984889358719624252012397309649 : Int) * 4563490031718418145628758415309271752303767420219383533047867519547484269626257277412653393449683268988926373914027309034065414755857245 * 9152820573773489578822170097588056939350256129960153745250568044120398352063150936055267304607150785684443597691642487610571223948532031085031055748916838400 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G035082P02LogY * q11EdgeS004G035082P02LogH0)) + ((2 : Rat) * ((q11EdgeS004G035082P02LogY * q11EdgeS004G035082P02LogP6) / ((1 : Rat) - (q11EdgeS004G035082P02LogY ^ 2))))) = N3.frac (172581573653978426018382909685028657868274797005047867412116628879111729418976532682709047323368420014279863717012840714293969938984889358719624252012397309649) (704767184180558697569307097514280384329969722006931838384293739397270673108862622076255582454750610497702157022256471546013984244036966393547391292666596556800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (704767184180558697569307097514280384329969722006931838384293739397270673108862622076255582454750610497702157022256471546013984244036966393547391292666596556800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1404587312650 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (704767184180558697569307097514280384329969722006931838384293739397270673108862622076255582454750610497702157022256471546013984244036966393547391292666596556800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((172581573653978426018382909685028657868274797005047867412116628879111729418976532682709047323368420014279863717012840714293969938984889358719624252012397309649 : Int) * 1404587312650 + (1 : Int) * 704767184180558697569307097514280384329969722006931838384293739397270673108862622076255582454750610497702157022256471546013984244036966393547391292666596556800) * (704767184180558697569307097514280384329969722006931838384293739397270673108862622076255582454750610497702157022256471546013984244036966393547391292666596556800 : Int) = (172581573654480187053694336465606667026696252567331932531538901939456600489670858075531299384792275267308978859716605444204052878068465584160931968920420593361 : Int) * 704767184180558697569307097514280384329969722006931838384293739397270673108862622076255582454750610497702157022256471546013984244036966393547391292666596556800 * 1404587312650 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G035082P02LogY * q11EdgeS004G035082P02LogH0)) + ((2 : Rat) * ((q11EdgeS004G035082P02LogY * q11EdgeS004G035082P02LogP6) / ((1 : Rat) - (q11EdgeS004G035082P02LogY ^ 2))))) + ((q11EdgeS004G035082P02LogUp - q11EdgeS004G035082P02LogDown) / q11EdgeS004G035082P02LogDown)) = N3.frac (172581573654480187053694336465606667026696252567331932531538901939456600489670858075531299384792275267308978859716605444204052878068465584160931968920420593361) (704767184180558697569307097514280384329969722006931838384293739397270673108862622076255582454750610497702157022256471546013984244036966393547391292666596556800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G035082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (704767184180558697569307097514280384329969722006931838384293739397270673108862622076255582454750610497702157022256471546013984244036966393547391292666596556800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (13442367251979040099512235594068153082465547981394421355901598728127873861481907311940299653143894395784419193692330771370200810318698242064426256039936000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((172581573654480187053694336465606667026696252567331932531538901939456600489670858075531299384792275267308978859716605444204052878068465584160931968920420593361 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 704767184180558697569307097514280384329969722006931838384293739397270673108862622076255582454750610497702157022256471546013984244036966393547391292666596556800) * (13442367251979040099512235594068153082465547981394421355901598728127873861481907311940299653143894395784419193692330771370200810318698242064426256039936000000000000000000000 : Int) = (12609271246345637094725951010745465705334247271329374911490836255631610762595859555315643582136227955733199464011594948290010600467163732293802879494739308413000988527495373 : Int) * 704767184180558697569307097514280384329969722006931838384293739397270673108862622076255582454750610497702157022256471546013984244036966393547391292666596556800 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G035082P02LogY * q11EdgeS004G035082P02LogH0)) + ((2 : Rat) * ((q11EdgeS004G035082P02LogY * q11EdgeS004G035082P02LogP6) / ((1 : Rat) - (q11EdgeS004G035082P02LogY ^ 2))))) + ((q11EdgeS004G035082P02LogUp - q11EdgeS004G035082P02LogDown) / q11EdgeS004G035082P02LogDown)) + ((q11EdgeS004G035082P02LogK : Rat) * L2.hi)) = N3.frac (12609271246345637094725951010745465705334247271329374911490836255631610762595859555315643582136227955733199464011594948290010600467163732293802879494739308413000988527495373) (13442367251979040099512235594068153082465547981394421355901598728127873861481907311940299653143894395784419193692330771370200810318698242064426256039936000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (13442367251979040099512235594068153082465547981394421355901598728127873861481907311940299653143894395784419193692330771370200810318698242064426256039936000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1031368961520 : Int) * 13442367251979040099512235594068153082465547981394421355901598728127873861481907311940299653143894395784419193692330771370200810318698242064426256039936000000000000000000000 ≤ (12609271246264968400789892166633101143469054871878873358838570591716915665295249986672358708836002985507732159262829755154644687290016298690319775265310290963745094986299187 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5828814317326017114621154851628290915306538924015104574751367460747231902205880037008710720478034670482298245626349516898012610327224409393400316008833189521555516515418112 rfl
  have hInt114 : (12609271246264968400789892166633101143469054871878873358838570591716915665295249986672358708836002985507732159262829755154644687290016298690319775265310290963745094986299187 : Int) * 1099511627776 < ((1031368961520 : Int)+1) * 13442367251979040099512235594068153082465547981394421355901598728127873861481907311940299653143894395784419193692330771370200810318698242064426256039936000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7613552934653022984891080742439862167159009057379316781150231267380641959276027274931588932665859725302120948065981254472188199991473832671025940031102810478444483484581887 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G035082P02LogY * q11EdgeS004G035082P02LogH0)) - ((2 : Rat) * ((q11EdgeS004G035082P02LogY * q11EdgeS004G035082P02LogP6) / ((1 : Rat) - (q11EdgeS004G035082P02LogY ^ 2))))) + ((q11EdgeS004G035082P02LogK : Rat) * L2.lo))) = N3.frac (1031368961520) 1099511627776 := root129_rdn_cert (1031368961520 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (13442367251979040099512235594068153082465547981394421355901598728127873861481907311940299653143894395784419193692330771370200810318698242064426256039936000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1031368961528 : Int)-1) * 13442367251979040099512235594068153082465547981394421355901598728127873861481907311940299653143894395784419193692330771370200810318698242064426256039936000000000000000000000 < (12609271246345637094725951010745465705334247271329374911490836255631610762595859555315643582136227955733199464011594948290010600467163732293802879494739308413000988527495373 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 428410533672736570142498957885969133291873150562145308679927203572045287851887787434891308075463874573636120057230428096669503802925989555385662408936176963538899538280447 rfl
  have hInt118 : (12609271246345637094725951010745465705334247271329374911490836255631610762595859555315643582136227955733199464011594948290010600467163732293802879494739308413000988527495373 : Int) * 1099511627776 ≤ (1031368961528 : Int) * 13442367251979040099512235594068153082465547981394421355901598728127873861481907311940299653143894395784419193692330771370200810318698242064426256039936000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13013956718306303529369736636182183949173674830832276047221671524555828573630019524505408345068430521210783073635100343273531306515772252509040593630999823036461100461719552 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G035082P02LogY * q11EdgeS004G035082P02LogH0)) + ((2 : Rat) * ((q11EdgeS004G035082P02LogY * q11EdgeS004G035082P02LogP6) / ((1 : Rat) - (q11EdgeS004G035082P02LogY ^ 2))))) + ((q11EdgeS004G035082P02LogUp - q11EdgeS004G035082P02LogDown) / q11EdgeS004G035082P02LogDown)) + ((q11EdgeS004G035082P02LogK : Rat) * L2.hi))) = N3.frac (1031368961528) 1099511627776 := root129_rup_cert (1031368961528 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G035082P02LogPositive.lo = N3.frac (64460560095) (68719476736) := rfl
  have hBridge121 : q11EdgeS004G035082P02LogPositive.hi = N3.frac (128921120191) (137438953472) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1031368961520 : Int) * 68719476736 = (64460560095 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G035082P02LogY * q11EdgeS004G035082P02LogH0)) - ((2 : Rat) * ((q11EdgeS004G035082P02LogY * q11EdgeS004G035082P02LogP6) / ((1 : Rat) - (q11EdgeS004G035082P02LogY ^ 2))))) + ((q11EdgeS004G035082P02LogK : Rat) * L2.lo))) = q11EdgeS004G035082P02LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1031368961528 : Int) * 137438953472 = (128921120191 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G035082P02LogY * q11EdgeS004G035082P02LogH0)) + ((2 : Rat) * ((q11EdgeS004G035082P02LogY * q11EdgeS004G035082P02LogP6) / ((1 : Rat) - (q11EdgeS004G035082P02LogY ^ 2))))) + ((q11EdgeS004G035082P02LogUp - q11EdgeS004G035082P02LogDown) / q11EdgeS004G035082P02LogDown)) + ((q11EdgeS004G035082P02LogK : Rat) * L2.hi))) = q11EdgeS004G035082P02LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G035082P02LogValue : QI := ⟨((64460560095 : Rat) / 68719476736), ((128921120191 : Rat) / 137438953472)⟩
theorem q11EdgeS004G035082P02LogValue_exact : logI q11EdgeS004G035082P02LogArgument = q11EdgeS004G035082P02LogValue := by
  refine q11LogI082_exact q11EdgeS004G035082P02LogArgument q11EdgeS004G035082P02LogK q11EdgeS004G035082P02LogPositive q11EdgeS004G035082P02LogValue q11EdgeS004G035082P02LogK_exact q11EdgeS004G035082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G035082P02LogArgument = N3.frac (2839323349608157399342521849141853241) (1111311845761858516815968106025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1111311845761858516815968106025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1111311845761858516815968106024999999 rfl
  have hInt7 : (0 : Int) * 1111311845761858516815968106025000000 < (2839323349608157399342521849141853241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2839323349608157399342521849141853240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G035082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G035082P02LogPositive.lo = N3.frac (64460560095) (68719476736) := rfl
  have hBridge10 : q11EdgeS004G035082P02LogPositive.hi = N3.frac (128921120191) (137438953472) := rfl
  have hBridge11 : q11EdgeS004G035082P02LogValue.lo = N3.frac (64460560095) (68719476736) := rfl
  have hBridge12 : q11EdgeS004G035082P02LogValue.hi = N3.frac (128921120191) (137438953472) := rfl
  have hInt13 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (64460560095 : Int) * 68719476736 = (64460560095 : Int) * 68719476736 := rfl
  have hBridge16 : q11EdgeS004G035082P02LogPositive.lo = q11EdgeS004G035082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (128921120191 : Int) * 137438953472 = (128921120191 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS004G035082P02LogPositive.hi = q11EdgeS004G035082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G035082P02AtanMagnitude : Rat := ((1311910864615327829 : Rat) / 1057456019375000000)
def q11EdgeS004G035082P02AtanReduced : Rat := ((1057456019375000000 : Rat) / 1311910864615327829)
def q11EdgeS004G035082P02AtanRatio : Rat := ((294091483654016513 : Rat) / 8420011516586311316)
def q11EdgeS004G035082P02AtanDown : Rat := ((38403392355 : Rat) / 1099511627776)
def q11EdgeS004G035082P02AtanUp : Rat := ((9600848089 : Rat) / 274877906944)
def q11EdgeS004G035082P02AtanIndex : Nat := 3
theorem q11EdgeS004G035082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G035082P02AtanArgument = q11EdgeS004G035082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS004G035082P02AtanArgument = N3.frac (1311910864615327829) (1057456019375000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1057456019375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1057456019374999999 rfl
  have hInt5 : (0 : Int) * 1057456019375000000 ≤ (1311910864615327829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1311910864615327829 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G035082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G035082P02AtanMagnitude = N3.frac (1311910864615327829) (1057456019375000000) := rfl
  have hInt8 : (1057456019375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1057456019375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1311910864615327829 : Int) * 1057456019375000000 = (1311910864615327829 : Int) * 1057456019375000000 := rfl
  have hBridge11 : q11EdgeS004G035082P02AtanArgument = q11EdgeS004G035082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G035082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS004G035082P02AtanMagnitude = q11EdgeS004G035082P02AtanReduced := by
  have hBridge1 : q11EdgeS004G035082P02AtanMagnitude = N3.frac (1311910864615327829) (1057456019375000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1057456019375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1057456019374999999 rfl
  have hInt5 : (1 : Int) * 1057456019375000000 < (1311910864615327829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 254454845240327828 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G035082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1057456019375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1311910864615327829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1311910864615327829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1057456019375000000 * (1311910864615327829 : Int) = (1057456019375000000 : Int) * 1 * (1311910864615327829 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G035082P02AtanMagnitude) = N3.frac (1057456019375000000) (1311910864615327829) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G035082P02AtanReduced = N3.frac (1057456019375000000) (1311910864615327829) := rfl
  have hInt14 : (1311910864615327829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1311910864615327829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1057456019375000000 : Int) * 1311910864615327829 = (1057456019375000000 : Int) * 1311910864615327829 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G035082P02AtanMagnitude) = q11EdgeS004G035082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G035082P02AtanIndex_exact : atIdx q11EdgeS004G035082P02AtanReduced = q11EdgeS004G035082P02AtanIndex := by
  have hBridge1 : q11EdgeS004G035082P02AtanReduced = N3.frac (1057456019375000000) (1311910864615327829) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (1311910864615327829 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1311910864615327828 rfl
  have hInt12 : (1 : Int) * 1311910864615327829 ≤ (1057456019375000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7147737290384672171 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G035082P02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (1311910864615327829 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1311910864615327828 rfl
  have hInt24 : (3 : Int) * 1311910864615327829 ≤ (1057456019375000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4523915561154016513 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G035082P02AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (1311910864615327829 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1311910864615327828 rfl
  have hInt36 : (5 : Int) * 1311910864615327829 ≤ (1057456019375000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1900093831923360855 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G035082P02AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G035082P02AtanIndex]
theorem q11EdgeS004G035082P02AtanRatio_exact : (q11EdgeS004G035082P02AtanReduced - (q11EdgeS004G035082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS004G035082P02AtanReduced * ((q11EdgeS004G035082P02AtanIndex : Rat) / 4)) = q11EdgeS004G035082P02AtanRatio := by
  have hBridge1 : q11EdgeS004G035082P02AtanReduced = N3.frac (1057456019375000000) (1311910864615327829) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G035082P02AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G035082P02AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G035082P02AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G035082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1311910864615327829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5247643458461311316 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1057456019375000000 : Int) * 4 - (3 : Int) * 1311910864615327829) * (5247643458461311316 : Int) = (294091483654016513 : Int) * 1311910864615327829 * 4 := rfl
  have hBridge16 : (q11EdgeS004G035082P02AtanReduced - ((q11EdgeS004G035082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (294091483654016513) (5247643458461311316) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1311910864615327829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1311910864615327829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1057456019375000000 : Int) * (3 : Int) * (1311910864615327829 : Int) = (793092014531250000 : Int) * 1311910864615327829 * 4 := rfl
  have hBridge22 : (q11EdgeS004G035082P02AtanReduced * ((q11EdgeS004G035082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (793092014531250000) (1311910864615327829) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1311910864615327829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1311910864615327829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1311910864615327829 + (793092014531250000 : Int) * 1) * (1311910864615327829 : Int) = (2105002879146577829 : Int) * 1 * 1311910864615327829 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G035082P02AtanReduced * ((q11EdgeS004G035082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2105002879146577829) (1311910864615327829) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5247643458461311316 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1311910864615327829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8420011516586311316 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2105002879146577829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (294091483654016513 : Int) * 1311910864615327829 * (8420011516586311316 : Int) = (294091483654016513 : Int) * 5247643458461311316 * (2105002879146577829 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G035082P02AtanReduced - ((q11EdgeS004G035082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G035082P02AtanReduced * ((q11EdgeS004G035082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (294091483654016513) (8420011516586311316) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G035082P02AtanRatio = N3.frac (294091483654016513) (8420011516586311316) := rfl
  have hInt35 : (8420011516586311316 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (8420011516586311316 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (294091483654016513 : Int) * 8420011516586311316 = (294091483654016513 : Int) * 8420011516586311316 := rfl
  have hBridge38 : ((q11EdgeS004G035082P02AtanReduced - ((q11EdgeS004G035082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G035082P02AtanReduced * ((q11EdgeS004G035082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G035082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G035082P02AtanDown_exact : rdn q11EdgeS004G035082P02AtanRatio = q11EdgeS004G035082P02AtanDown := by
  have hBridge1 : q11EdgeS004G035082P02AtanRatio = N3.frac (294091483654016513) (8420011516586311316) := rfl
  have hInt2 : 0 < (8420011516586311316 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (38403392355 : Int) * 8420011516586311316 ≤ (294091483654016513 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2403888918489075908 rfl
  have hInt4 : (294091483654016513 : Int) * 1099511627776 < ((38403392355 : Int)+1) * 8420011516586311316 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6016122598097235407 rfl
  have hBridge5 : (rdn q11EdgeS004G035082P02AtanRatio) = N3.frac (38403392355) 1099511627776 := root129_rdn_cert (38403392355 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G035082P02AtanDown = N3.frac (38403392355) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (38403392355 : Int) * 1099511627776 = (38403392355 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G035082P02AtanRatio) = q11EdgeS004G035082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G035082P02AtanUp_exact : rup q11EdgeS004G035082P02AtanRatio = q11EdgeS004G035082P02AtanUp := by
  have hBridge1 : q11EdgeS004G035082P02AtanRatio = N3.frac (294091483654016513) (8420011516586311316) := rfl
  have hInt2 : 0 < (8420011516586311316 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((38403392356 : Int)-1) * 8420011516586311316 < (294091483654016513 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2403888918489075907 rfl
  have hInt4 : (294091483654016513 : Int) * 1099511627776 ≤ (38403392356 : Int) * 8420011516586311316 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6016122598097235408 rfl
  have hBridge5 : (rup q11EdgeS004G035082P02AtanRatio) = N3.frac (38403392356) 1099511627776 := root129_rup_cert (38403392356 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G035082P02AtanUp = N3.frac (9600848089) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (38403392356 : Int) * 274877906944 = (9600848089 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G035082P02AtanRatio) = q11EdgeS004G035082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G035082P02AtanH0 : Rat := ((198752444673528128416804283891844781432419509541641376388498230578802962858476139730894931534744563613218394601490277410977 : Rat) / (77 * 2 ^ 400))
def q11EdgeS004G035082P02AtanH1 : Rat := ((164350719425799228574992955003848230221076269683614553865581767052368903897693545025244108495922997 : Rat) / (231 * 2 ^ 320))
def q11EdgeS004G035082P02AtanH2 : Rat := ((135928786465858718722842334313313304499860759433574088138706168412896953877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS004G035082P02AtanH3 : Rat := ((16061279120206621969709360746884183937478298345911 : Rat) / (77 * 2 ^ 160))
def q11EdgeS004G035082P02AtanH4 : Rat := ((13284910630861572269753711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G035082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G035082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G035082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G035082P02AtanP1 : Rat := ((1474820544372072446025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G035082P02AtanP2 : Rat := ((2175095638101936110646440180291026538300625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G035082P02AtanP3 : Rat := ((3207875733046817696563722655336765879374688838503701890536265625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G035082P02AtanP4 : Rat := ((4731041034890068623253905763411614083070875473484458341829862284220245150062875390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G035082P02AtanP5 : Rat := ((6977436514523183997240851547753636889940053957142124608100397894525637002507811890614812229134621103515625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G035082P02AtanP6 : Rat := ((10290466718670657994365638685105801222426461276191370491288766450922014159377014213360536495541807472310995617996643320556640625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G035082P02AtanH6_exact : hsum (-q11EdgeS004G035082P02AtanDown ^ 2) 6 0 = q11EdgeS004G035082P02AtanH6 := by
  have hBridge1 : q11EdgeS004G035082P02AtanDown = N3.frac (38403392355) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38403392355 : Int) * (38403392355 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1474820544372072446025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G035082P02AtanDown * q11EdgeS004G035082P02AtanDown) = N3.frac (1474820544372072446025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P02AtanDown ^ 2) = (q11EdgeS004G035082P02AtanDown * q11EdgeS004G035082P02AtanDown) := pow_two q11EdgeS004G035082P02AtanDown
  have hBridge8 : (q11EdgeS004G035082P02AtanDown ^ 2) = N3.frac (1474820544372072446025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G035082P02AtanDown ^ 2)) = N3.frac (-1474820544372072446025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1474820544372072446025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G035082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G035082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G035082P02AtanH5_exact : hsum (-q11EdgeS004G035082P02AtanDown ^ 2) 5 1 = q11EdgeS004G035082P02AtanH5 := by
  have hBridge1 : q11EdgeS004G035082P02AtanDown = N3.frac (38403392355) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38403392355 : Int) * (38403392355 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1474820544372072446025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G035082P02AtanDown * q11EdgeS004G035082P02AtanDown) = N3.frac (1474820544372072446025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P02AtanDown ^ 2) = (q11EdgeS004G035082P02AtanDown * q11EdgeS004G035082P02AtanDown) := pow_two q11EdgeS004G035082P02AtanDown
  have hBridge8 : (q11EdgeS004G035082P02AtanDown ^ 2) = N3.frac (1474820544372072446025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G035082P02AtanDown ^ 2)) = N3.frac (-1474820544372072446025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1474820544372072446025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G035082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G035082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1474820544372072446025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G035082P02AtanDown ^ 2)) * q11EdgeS004G035082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G035082P02AtanDown ^ 2)) * q11EdgeS004G035082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G035082P02AtanDown ^ 2)) * q11EdgeS004G035082P02AtanH6)) = q11EdgeS004G035082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G035082P02AtanDown ^ 2) 5 0 q11EdgeS004G035082P02AtanH6 q11EdgeS004G035082P02AtanH5 q11EdgeS004G035082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_4a04130908d32b16 : q11EdgeS004G035082P02AtanH4 = N3.frac (13284910630861572269753711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G035082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082P02AtanH4_exact : hsum (-q11EdgeS004G035082P02AtanDown ^ 2) 4 2 = q11EdgeS004G035082P02AtanH4 := by
  have hBridge1 : q11EdgeS004G035082P02AtanDown = N3.frac (38403392355) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38403392355 : Int) * (38403392355 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1474820544372072446025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G035082P02AtanDown * q11EdgeS004G035082P02AtanDown) = N3.frac (1474820544372072446025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P02AtanDown ^ 2) = (q11EdgeS004G035082P02AtanDown * q11EdgeS004G035082P02AtanDown) := pow_two q11EdgeS004G035082P02AtanDown
  have hBridge8 : (q11EdgeS004G035082P02AtanDown ^ 2) = N3.frac (1474820544372072446025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G035082P02AtanDown ^ 2)) = N3.frac (-1474820544372072446025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1474820544372072446025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G035082P02AtanH4 = N3.frac (13284910630861572269753711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4a04130908d32b16
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G035082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1474820544372072446025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1474820544372072446025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G035082P02AtanDown ^ 2)) * q11EdgeS004G035082P02AtanH5) = N3.frac (-1474820544372072446025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1474820544372072446025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13284910630861572269753711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G035082P02AtanDown ^ 2)) * q11EdgeS004G035082P02AtanH5)) = N3.frac (13284910630861572269753711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13284910630861572269753711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13284910630861572269753711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G035082P02AtanDown ^ 2)) * q11EdgeS004G035082P02AtanH5)) = q11EdgeS004G035082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G035082P02AtanDown ^ 2) 4 1 q11EdgeS004G035082P02AtanH5 q11EdgeS004G035082P02AtanH4 q11EdgeS004G035082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d1a04380580761be : q11EdgeS004G035082P02AtanH3 = N3.frac (16061279120206621969709360746884183937478298345911) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G035082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082P02AtanH3_exact : hsum (-q11EdgeS004G035082P02AtanDown ^ 2) 3 3 = q11EdgeS004G035082P02AtanH3 := by
  have hBridge1 : q11EdgeS004G035082P02AtanDown = N3.frac (38403392355) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38403392355 : Int) * (38403392355 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1474820544372072446025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G035082P02AtanDown * q11EdgeS004G035082P02AtanDown) = N3.frac (1474820544372072446025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P02AtanDown ^ 2) = (q11EdgeS004G035082P02AtanDown * q11EdgeS004G035082P02AtanDown) := pow_two q11EdgeS004G035082P02AtanDown
  have hBridge8 : (q11EdgeS004G035082P02AtanDown ^ 2) = N3.frac (1474820544372072446025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G035082P02AtanDown ^ 2)) = N3.frac (-1474820544372072446025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1474820544372072446025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G035082P02AtanH3 = N3.frac (16061279120206621969709360746884183937478298345911) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d1a04380580761be
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G035082P02AtanH4 = N3.frac (13284910630861572269753711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4a04130908d32b16
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1474820544372072446025 : Int) * (13284910630861572269753711 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-2176984347615732933024630427847039819565660975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G035082P02AtanDown ^ 2)) * q11EdgeS004G035082P02AtanH4) = N3.frac (-2176984347615732933024630427847039819565660975) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-2176984347615732933024630427847039819565660975 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16061279120206621969709360746884183937478298345911 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G035082P02AtanDown ^ 2)) * q11EdgeS004G035082P02AtanH4)) = N3.frac (16061279120206621969709360746884183937478298345911) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16061279120206621969709360746884183937478298345911 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16061279120206621969709360746884183937478298345911 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G035082P02AtanDown ^ 2)) * q11EdgeS004G035082P02AtanH4)) = q11EdgeS004G035082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G035082P02AtanDown ^ 2) 3 2 q11EdgeS004G035082P02AtanH4 q11EdgeS004G035082P02AtanH3 q11EdgeS004G035082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_8078c944328e11a7 : q11EdgeS004G035082P02AtanH2 = N3.frac (135928786465858718722842334313313304499860759433574088138706168412896953877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G035082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082P02AtanH2_exact : hsum (-q11EdgeS004G035082P02AtanDown ^ 2) 2 4 = q11EdgeS004G035082P02AtanH2 := by
  have hBridge1 : q11EdgeS004G035082P02AtanDown = N3.frac (38403392355) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38403392355 : Int) * (38403392355 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1474820544372072446025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G035082P02AtanDown * q11EdgeS004G035082P02AtanDown) = N3.frac (1474820544372072446025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P02AtanDown ^ 2) = (q11EdgeS004G035082P02AtanDown * q11EdgeS004G035082P02AtanDown) := pow_two q11EdgeS004G035082P02AtanDown
  have hBridge8 : (q11EdgeS004G035082P02AtanDown ^ 2) = N3.frac (1474820544372072446025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G035082P02AtanDown ^ 2)) = N3.frac (-1474820544372072446025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1474820544372072446025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G035082P02AtanH2 = N3.frac (135928786465858718722842334313313304499860759433574088138706168412896953877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8078c944328e11a7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G035082P02AtanH3 = N3.frac (16061279120206621969709360746884183937478298345911) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d1a04380580761be
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1474820544372072446025 : Int) * (16061279120206621969709360746884183937478298345911 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-23687504415374931014314648778284243771100125169714327331501817326953775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G035082P02AtanDown ^ 2)) * q11EdgeS004G035082P02AtanH3) = N3.frac (-23687504415374931014314648778284243771100125169714327331501817326953775) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-23687504415374931014314648778284243771100125169714327331501817326953775 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135928786465858718722842334313313304499860759433574088138706168412896953877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G035082P02AtanDown ^ 2)) * q11EdgeS004G035082P02AtanH3)) = N3.frac (135928786465858718722842334313313304499860759433574088138706168412896953877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135928786465858718722842334313313304499860759433574088138706168412896953877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135928786465858718722842334313313304499860759433574088138706168412896953877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G035082P02AtanDown ^ 2)) * q11EdgeS004G035082P02AtanH3)) = q11EdgeS004G035082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G035082P02AtanDown ^ 2) 2 3 q11EdgeS004G035082P02AtanH3 q11EdgeS004G035082P02AtanH2 q11EdgeS004G035082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_89c6f931467642de : q11EdgeS004G035082P02AtanH1 = N3.frac (164350719425799228574992955003848230221076269683614553865581767052368903897693545025244108495922997) (((231 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G035082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082P02AtanH1_exact : hsum (-q11EdgeS004G035082P02AtanDown ^ 2) 1 5 = q11EdgeS004G035082P02AtanH1 := by
  have hBridge1 : q11EdgeS004G035082P02AtanDown = N3.frac (38403392355) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38403392355 : Int) * (38403392355 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1474820544372072446025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G035082P02AtanDown * q11EdgeS004G035082P02AtanDown) = N3.frac (1474820544372072446025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P02AtanDown ^ 2) = (q11EdgeS004G035082P02AtanDown * q11EdgeS004G035082P02AtanDown) := pow_two q11EdgeS004G035082P02AtanDown
  have hBridge8 : (q11EdgeS004G035082P02AtanDown ^ 2) = N3.frac (1474820544372072446025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G035082P02AtanDown ^ 2)) = N3.frac (-1474820544372072446025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1474820544372072446025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G035082P02AtanH1 = N3.frac (164350719425799228574992955003848230221076269683614553865581767052368903897693545025244108495922997) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_89c6f931467642de
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G035082P02AtanH2 = N3.frac (135928786465858718722842334313313304499860759433574088138706168412896953877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8078c944328e11a7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1474820544372072446025 : Int) * (135928786465858718722842334313313304499860759433574088138706168412896953877 : Int) * (((77 * 2 ^ 320 : Nat) : Int) : Int) = (-40094113370282589807905457069094201110659512615903140113478916647338329138592442174657399397785 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G035082P02AtanDown ^ 2)) * q11EdgeS004G035082P02AtanH2) = N3.frac (-40094113370282589807905457069094201110659512615903140113478916647338329138592442174657399397785) (((77 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 320 : Nat) : Int) + (-40094113370282589807905457069094201110659512615903140113478916647338329138592442174657399397785 : Int) * 3) * (((231 * 2 ^ 320 : Nat) : Int) : Int) = (164350719425799228574992955003848230221076269683614553865581767052368903897693545025244108495922997 : Int) * 3 * ((77 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G035082P02AtanDown ^ 2)) * q11EdgeS004G035082P02AtanH2)) = N3.frac (164350719425799228574992955003848230221076269683614553865581767052368903897693545025244108495922997) (((231 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (164350719425799228574992955003848230221076269683614553865581767052368903897693545025244108495922997 : Int) * ((231 * 2 ^ 320 : Nat) : Int) = (164350719425799228574992955003848230221076269683614553865581767052368903897693545025244108495922997 : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G035082P02AtanDown ^ 2)) * q11EdgeS004G035082P02AtanH2)) = q11EdgeS004G035082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G035082P02AtanDown ^ 2) 1 4 q11EdgeS004G035082P02AtanH2 q11EdgeS004G035082P02AtanH1 q11EdgeS004G035082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_9c0ea9f705fca8f2 : q11EdgeS004G035082P02AtanH0 = N3.frac (198752444673528128416804283891844781432419509541641376388498230578802962858476139730894931534744563613218394601490277410977) (((77 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G035082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082P02AtanH0_exact : hsum (-q11EdgeS004G035082P02AtanDown ^ 2) 0 6 = q11EdgeS004G035082P02AtanH0 := by
  have hBridge1 : q11EdgeS004G035082P02AtanDown = N3.frac (38403392355) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38403392355 : Int) * (38403392355 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1474820544372072446025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G035082P02AtanDown * q11EdgeS004G035082P02AtanDown) = N3.frac (1474820544372072446025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082P02AtanDown ^ 2) = (q11EdgeS004G035082P02AtanDown * q11EdgeS004G035082P02AtanDown) := pow_two q11EdgeS004G035082P02AtanDown
  have hBridge8 : (q11EdgeS004G035082P02AtanDown ^ 2) = N3.frac (1474820544372072446025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G035082P02AtanDown ^ 2)) = N3.frac (-1474820544372072446025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1474820544372072446025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G035082P02AtanH0 = N3.frac (198752444673528128416804283891844781432419509541641376388498230578802962858476139730894931534744563613218394601490277410977) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9c0ea9f705fca8f2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G035082P02AtanH1 = N3.frac (164350719425799228574992955003848230221076269683614553865581767052368903897693545025244108495922997) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_89c6f931467642de
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1474820544372072446025 : Int) * (164350719425799228574992955003848230221076269683614553865581767052368903897693545025244108495922997 : Int) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (-80795939163832986701492352387132890967836506208834099462539874826904036820632255587760667826049407346149640411279578975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G035082P02AtanDown ^ 2)) * q11EdgeS004G035082P02AtanH1) = N3.frac (-80795939163832986701492352387132890967836506208834099462539874826904036820632255587760667826049407346149640411279578975) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 400 : Nat) : Int) + (-80795939163832986701492352387132890967836506208834099462539874826904036820632255587760667826049407346149640411279578975 : Int) * 1) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (198752444673528128416804283891844781432419509541641376388498230578802962858476139730894931534744563613218394601490277410977 : Int) * 1 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G035082P02AtanDown ^ 2)) * q11EdgeS004G035082P02AtanH1)) = N3.frac (198752444673528128416804283891844781432419509541641376388498230578802962858476139730894931534744563613218394601490277410977) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (198752444673528128416804283891844781432419509541641376388498230578802962858476139730894931534744563613218394601490277410977 : Int) * ((77 * 2 ^ 400 : Nat) : Int) = (198752444673528128416804283891844781432419509541641376388498230578802962858476139730894931534744563613218394601490277410977 : Int) * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G035082P02AtanDown ^ 2)) * q11EdgeS004G035082P02AtanH1)) = q11EdgeS004G035082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G035082P02AtanDown ^ 2) 0 5 q11EdgeS004G035082P02AtanH1 q11EdgeS004G035082P02AtanH0 q11EdgeS004G035082P02AtanH1_exact hBridge33
theorem q11EdgeS004G035082P02AtanP0_exact : (q11EdgeS004G035082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G035082P02AtanP0 := by
  have hBridge1 : q11EdgeS004G035082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G035082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_487e66c0560d21f4 : q11EdgeS004G035082P02AtanP1 = N3.frac (1474820544372072446025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G035082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082P02AtanP1_exact : (q11EdgeS004G035082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G035082P02AtanP1 := by
  have hBridge1 : q11EdgeS004G035082P02AtanP1 = N3.frac (1474820544372072446025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_487e66c0560d21f4
  have hBridge2 : q11EdgeS004G035082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G035082P02AtanDown = N3.frac (38403392355) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38403392355 : Int) * (38403392355 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1474820544372072446025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G035082P02AtanDown * q11EdgeS004G035082P02AtanDown) = N3.frac (1474820544372072446025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082P02AtanDown ^ 2) = (q11EdgeS004G035082P02AtanDown * q11EdgeS004G035082P02AtanDown) := pow_two q11EdgeS004G035082P02AtanDown
  have hBridge10 : (q11EdgeS004G035082P02AtanDown ^ 2) = N3.frac (1474820544372072446025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1474820544372072446025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1474820544372072446025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082P02AtanP0 * (q11EdgeS004G035082P02AtanDown ^ 2)) = N3.frac (1474820544372072446025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1474820544372072446025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1474820544372072446025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G035082P02AtanP0 * (q11EdgeS004G035082P02AtanDown ^ 2)) = q11EdgeS004G035082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082P02AtanDown ^ 2) 0 q11EdgeS004G035082P02AtanP0 q11EdgeS004G035082P02AtanP1 q11EdgeS004G035082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_aef84290aeb9023a : q11EdgeS004G035082P02AtanP2 = N3.frac (2175095638101936110646440180291026538300625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G035082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082P02AtanP2_exact : (q11EdgeS004G035082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G035082P02AtanP2 := by
  have hBridge1 : q11EdgeS004G035082P02AtanP2 = N3.frac (2175095638101936110646440180291026538300625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_aef84290aeb9023a
  have hBridge2 : q11EdgeS004G035082P02AtanP1 = N3.frac (1474820544372072446025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_487e66c0560d21f4
  have hBridge3 : q11EdgeS004G035082P02AtanDown = N3.frac (38403392355) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38403392355 : Int) * (38403392355 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1474820544372072446025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G035082P02AtanDown * q11EdgeS004G035082P02AtanDown) = N3.frac (1474820544372072446025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082P02AtanDown ^ 2) = (q11EdgeS004G035082P02AtanDown * q11EdgeS004G035082P02AtanDown) := pow_two q11EdgeS004G035082P02AtanDown
  have hBridge10 : (q11EdgeS004G035082P02AtanDown ^ 2) = N3.frac (1474820544372072446025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1474820544372072446025 : Int) * (1474820544372072446025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (2175095638101936110646440180291026538300625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082P02AtanP1 * (q11EdgeS004G035082P02AtanDown ^ 2)) = N3.frac (2175095638101936110646440180291026538300625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2175095638101936110646440180291026538300625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (2175095638101936110646440180291026538300625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G035082P02AtanP1 * (q11EdgeS004G035082P02AtanDown ^ 2)) = q11EdgeS004G035082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082P02AtanDown ^ 2) 1 q11EdgeS004G035082P02AtanP1 q11EdgeS004G035082P02AtanP2 q11EdgeS004G035082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_62876e4bd2b71ad9 : q11EdgeS004G035082P02AtanP3 = N3.frac (3207875733046817696563722655336765879374688838503701890536265625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G035082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082P02AtanP3_exact : (q11EdgeS004G035082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G035082P02AtanP3 := by
  have hBridge1 : q11EdgeS004G035082P02AtanP3 = N3.frac (3207875733046817696563722655336765879374688838503701890536265625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_62876e4bd2b71ad9
  have hBridge2 : q11EdgeS004G035082P02AtanP2 = N3.frac (2175095638101936110646440180291026538300625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_aef84290aeb9023a
  have hBridge3 : q11EdgeS004G035082P02AtanDown = N3.frac (38403392355) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38403392355 : Int) * (38403392355 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1474820544372072446025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G035082P02AtanDown * q11EdgeS004G035082P02AtanDown) = N3.frac (1474820544372072446025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082P02AtanDown ^ 2) = (q11EdgeS004G035082P02AtanDown * q11EdgeS004G035082P02AtanDown) := pow_two q11EdgeS004G035082P02AtanDown
  have hBridge10 : (q11EdgeS004G035082P02AtanDown ^ 2) = N3.frac (1474820544372072446025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2175095638101936110646440180291026538300625 : Int) * (1474820544372072446025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (3207875733046817696563722655336765879374688838503701890536265625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082P02AtanP2 * (q11EdgeS004G035082P02AtanDown ^ 2)) = N3.frac (3207875733046817696563722655336765879374688838503701890536265625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3207875733046817696563722655336765879374688838503701890536265625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (3207875733046817696563722655336765879374688838503701890536265625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G035082P02AtanP2 * (q11EdgeS004G035082P02AtanDown ^ 2)) = q11EdgeS004G035082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082P02AtanDown ^ 2) 2 q11EdgeS004G035082P02AtanP2 q11EdgeS004G035082P02AtanP3 q11EdgeS004G035082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_cb4a6d38c06eee6b : q11EdgeS004G035082P02AtanP4 = N3.frac (4731041034890068623253905763411614083070875473484458341829862284220245150062875390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G035082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082P02AtanP4_exact : (q11EdgeS004G035082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G035082P02AtanP4 := by
  have hBridge1 : q11EdgeS004G035082P02AtanP4 = N3.frac (4731041034890068623253905763411614083070875473484458341829862284220245150062875390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cb4a6d38c06eee6b
  have hBridge2 : q11EdgeS004G035082P02AtanP3 = N3.frac (3207875733046817696563722655336765879374688838503701890536265625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_62876e4bd2b71ad9
  have hBridge3 : q11EdgeS004G035082P02AtanDown = N3.frac (38403392355) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38403392355 : Int) * (38403392355 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1474820544372072446025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G035082P02AtanDown * q11EdgeS004G035082P02AtanDown) = N3.frac (1474820544372072446025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082P02AtanDown ^ 2) = (q11EdgeS004G035082P02AtanDown * q11EdgeS004G035082P02AtanDown) := pow_two q11EdgeS004G035082P02AtanDown
  have hBridge10 : (q11EdgeS004G035082P02AtanDown ^ 2) = N3.frac (1474820544372072446025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3207875733046817696563722655336765879374688838503701890536265625 : Int) * (1474820544372072446025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (4731041034890068623253905763411614083070875473484458341829862284220245150062875390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082P02AtanP3 * (q11EdgeS004G035082P02AtanDown ^ 2)) = N3.frac (4731041034890068623253905763411614083070875473484458341829862284220245150062875390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4731041034890068623253905763411614083070875473484458341829862284220245150062875390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (4731041034890068623253905763411614083070875473484458341829862284220245150062875390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G035082P02AtanP3 * (q11EdgeS004G035082P02AtanDown ^ 2)) = q11EdgeS004G035082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082P02AtanDown ^ 2) 3 q11EdgeS004G035082P02AtanP3 q11EdgeS004G035082P02AtanP4 q11EdgeS004G035082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_9e4032a614710de8 : q11EdgeS004G035082P02AtanP5 = N3.frac (6977436514523183997240851547753636889940053957142124608100397894525637002507811890614812229134621103515625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G035082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082P02AtanP5_exact : (q11EdgeS004G035082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G035082P02AtanP5 := by
  have hBridge1 : q11EdgeS004G035082P02AtanP5 = N3.frac (6977436514523183997240851547753636889940053957142124608100397894525637002507811890614812229134621103515625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9e4032a614710de8
  have hBridge2 : q11EdgeS004G035082P02AtanP4 = N3.frac (4731041034890068623253905763411614083070875473484458341829862284220245150062875390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cb4a6d38c06eee6b
  have hBridge3 : q11EdgeS004G035082P02AtanDown = N3.frac (38403392355) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38403392355 : Int) * (38403392355 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1474820544372072446025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G035082P02AtanDown * q11EdgeS004G035082P02AtanDown) = N3.frac (1474820544372072446025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082P02AtanDown ^ 2) = (q11EdgeS004G035082P02AtanDown * q11EdgeS004G035082P02AtanDown) := pow_two q11EdgeS004G035082P02AtanDown
  have hBridge10 : (q11EdgeS004G035082P02AtanDown ^ 2) = N3.frac (1474820544372072446025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4731041034890068623253905763411614083070875473484458341829862284220245150062875390625 : Int) * (1474820544372072446025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (6977436514523183997240851547753636889940053957142124608100397894525637002507811890614812229134621103515625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082P02AtanP4 * (q11EdgeS004G035082P02AtanDown ^ 2)) = N3.frac (6977436514523183997240851547753636889940053957142124608100397894525637002507811890614812229134621103515625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6977436514523183997240851547753636889940053957142124608100397894525637002507811890614812229134621103515625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (6977436514523183997240851547753636889940053957142124608100397894525637002507811890614812229134621103515625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G035082P02AtanP4 * (q11EdgeS004G035082P02AtanDown ^ 2)) = q11EdgeS004G035082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082P02AtanDown ^ 2) 4 q11EdgeS004G035082P02AtanP4 q11EdgeS004G035082P02AtanP5 q11EdgeS004G035082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b82442c230b0cbe1 : q11EdgeS004G035082P02AtanP6 = N3.frac (10290466718670657994365638685105801222426461276191370491288766450922014159377014213360536495541807472310995617996643320556640625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G035082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082P02AtanP6_exact : (q11EdgeS004G035082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G035082P02AtanP6 := by
  have hBridge1 : q11EdgeS004G035082P02AtanP6 = N3.frac (10290466718670657994365638685105801222426461276191370491288766450922014159377014213360536495541807472310995617996643320556640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b82442c230b0cbe1
  have hBridge2 : q11EdgeS004G035082P02AtanP5 = N3.frac (6977436514523183997240851547753636889940053957142124608100397894525637002507811890614812229134621103515625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9e4032a614710de8
  have hBridge3 : q11EdgeS004G035082P02AtanDown = N3.frac (38403392355) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38403392355 : Int) * (38403392355 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1474820544372072446025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G035082P02AtanDown * q11EdgeS004G035082P02AtanDown) = N3.frac (1474820544372072446025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082P02AtanDown ^ 2) = (q11EdgeS004G035082P02AtanDown * q11EdgeS004G035082P02AtanDown) := pow_two q11EdgeS004G035082P02AtanDown
  have hBridge10 : (q11EdgeS004G035082P02AtanDown ^ 2) = N3.frac (1474820544372072446025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6977436514523183997240851547753636889940053957142124608100397894525637002507811890614812229134621103515625 : Int) * (1474820544372072446025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (10290466718670657994365638685105801222426461276191370491288766450922014159377014213360536495541807472310995617996643320556640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082P02AtanP5 * (q11EdgeS004G035082P02AtanDown ^ 2)) = N3.frac (10290466718670657994365638685105801222426461276191370491288766450922014159377014213360536495541807472310995617996643320556640625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10290466718670657994365638685105801222426461276191370491288766450922014159377014213360536495541807472310995617996643320556640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (10290466718670657994365638685105801222426461276191370491288766450922014159377014213360536495541807472310995617996643320556640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G035082P02AtanP5 * (q11EdgeS004G035082P02AtanDown ^ 2)) = q11EdgeS004G035082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082P02AtanDown ^ 2) 5 q11EdgeS004G035082P02AtanP5 q11EdgeS004G035082P02AtanP6 q11EdgeS004G035082P02AtanP5_exact hBridge19
def q11EdgeS004G035082P02AtanSeries : QI := ⟨((119956855830814173725073969912722183961781621995177849715165883541536710212357323390837278632641081917002981896481255098357166499268706783436685900283749496105 : Rat) / (1001 * 2 ^ 520)), ((119956855833939044084799358096964679968285295737391990826821750362210574369430588074678584053872339123600377740796907918824308876773112253989966339956888931031 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS004G035082P02AtanShifted : QI := ⟨((1111468344331539992731028406013331941707904496333536430258196876585685743858386263314027004134166902227509219616364252751770520993819376621989055353738924836262816430599011901 : Rat) / (477313995361328125 * 2 ^ 520)), ((1111468344333030047034751369066624152367337916081916318037861497551832016763008910430289282588242612553076816502267950159127393162053172570018029884277005821882453586684838339 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS004G035082P02AtanPositive : QI := ⟨((1462017542162580722962245145140642342847043507688297743949669872078458778146402384304000267156189315389887275275271282553120297444583726919660167002235765749615870827998051901 : Rat) / (477313995361328125 * 2 ^ 520)), ((1462017542164070777274159768190194648536184934652988698607756639764827820686706968068923120435767723789050255567220555113747263539846741945389707717279924931351462624376291779 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS004G035082P02AtanValue : QI := ⟨((490592043723 : Rat) / 549755813888), ((122648010931 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_2fcfe3260be6dac1 : q11EdgeS004G035082P02AtanSeries.lo = N3.frac (119956855830814173725073969912722183961781621995177849715165883541536710212357323390837278632641081917002981896481255098357166499268706783436685900283749496105) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G035082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_470728266f790e4f : q11EdgeS004G035082P02AtanSeries.hi = N3.frac (119956855833939044084799358096964679968285295737391990826821750362210574369430588074678584053872339123600377740796907918824308876773112253989966339956888931031) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G035082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082P02AtanSeries_exact : atser q11EdgeS004G035082P02AtanRatio = q11EdgeS004G035082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G035082P02AtanRatio q11EdgeS004G035082P02AtanDown q11EdgeS004G035082P02AtanUp q11EdgeS004G035082P02AtanH0 q11EdgeS004G035082P02AtanP6 q11EdgeS004G035082P02AtanSeries
    q11EdgeS004G035082P02AtanDown_exact q11EdgeS004G035082P02AtanUp_exact q11EdgeS004G035082P02AtanH0_exact q11EdgeS004G035082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G035082P02AtanDown = N3.frac (38403392355) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G035082P02AtanUp = N3.frac (9600848089) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G035082P02AtanH0 = N3.frac (198752444673528128416804283891844781432419509541641376388498230578802962858476139730894931534744563613218394601490277410977) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9c0ea9f705fca8f2
  have hBridge7 : q11EdgeS004G035082P02AtanP6 = N3.frac (10290466718670657994365638685105801222426461276191370491288766450922014159377014213360536495541807472310995617996643320556640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b82442c230b0cbe1
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (38403392355 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38403392355 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G035082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (38403392355 : Int) * (198752444673528128416804283891844781432419509541641376388498230578802962858476139730894931534744563613218394601490277410977 : Int) * (((77 * 2 ^ 440 : Nat) : Int) : Int) = (7632768114312930597719359889543321526108425341884319988149730458141028928890551531491362171009657791141682472184244991131543314880835 : Int) * 1099511627776 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G035082P02AtanDown * q11EdgeS004G035082P02AtanH0) = N3.frac (7632768114312930597719359889543321526108425341884319988149730458141028928890551531491362171009657791141682472184244991131543314880835) (((77 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (38403392355 : Int) * (10290466718670657994365638685105801222426461276191370491288766450922014159377014213360536495541807472310995617996643320556640625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (395188830913178682983641001754284379031482017523791221042131607618718961269420979204096366111588740665029963298610792512326706922607421875 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G035082P02AtanDown * q11EdgeS004G035082P02AtanP6) = N3.frac (395188830913178682983641001754284379031482017523791221042131607618718961269420979204096366111588740665029963298610792512326706922607421875) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (395188830913178682983641001754284379031482017523791221042131607618718961269420979204096366111588740665029963298610792512326706922607421875 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (395188830913178682983641001754284379031482017523791221042131607618718961269420979204096366111588740665029963298610792512326706922607421875 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G035082P02AtanDown * q11EdgeS004G035082P02AtanP6) / (13 : Rat)) = N3.frac (395188830913178682983641001754284379031482017523791221042131607618718961269420979204096366111588740665029963298610792512326706922607421875) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((7632768114312930597719359889543321526108425341884319988149730458141028928890551531491362171009657791141682472184244991131543314880835 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (395188830913178682983641001754284379031482017523791221042131607618718961269420979204096366111588740665029963298610792512326706922607421875 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (119956855830814173725073969912722183961781621995177849715165883541536710212357323390837278632641081917002981896481255098357166499268706783436685900283749496105 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G035082P02AtanDown * q11EdgeS004G035082P02AtanH0) - ((q11EdgeS004G035082P02AtanDown * q11EdgeS004G035082P02AtanP6) / (13 : Rat))) = N3.frac (119956855830814173725073969912722183961781621995177849715165883541536710212357323390837278632641081917002981896481255098357166499268706783436685900283749496105) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((7632768114312930597719359889543321526108425341884319988149730458141028928890551531491362171009657791141682472184244991131543314880835 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (395188830913178682983641001754284379031482017523791221042131607618718961269420979204096366111588740665029963298610792512326706922607421875 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (119956855830814173785933049873351701141262336265337644086014114240200558252845590964119998668131912714433822277665921160771780847254768830334998766365292464855 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G035082P02AtanDown * q11EdgeS004G035082P02AtanH0) + ((q11EdgeS004G035082P02AtanDown * q11EdgeS004G035082P02AtanP6) / (13 : Rat))) = N3.frac (119956855830814173785933049873351701141262336265337644086014114240200558252845590964119998668131912714433822277665921160771780847254768830334998766365292464855) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((9600848089 : Int) * 1099511627776 - (38403392355 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G035082P02AtanUp - q11EdgeS004G035082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((119956855830814173785933049873351701141262336265337644086014114240200558252845590964119998668131912714433822277665921160771780847254768830334998766365292464855 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 520 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (119956855833939044084799358096964679968285295737391990826821750362210574369430588074678584053872339123600377740796907918824308876773112253989966339956888931031 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G035082P02AtanDown * q11EdgeS004G035082P02AtanH0) + ((q11EdgeS004G035082P02AtanDown * q11EdgeS004G035082P02AtanP6) / (13 : Rat))) + (q11EdgeS004G035082P02AtanUp - q11EdgeS004G035082P02AtanDown)) = N3.frac (119956855833939044084799358096964679968285295737391990826821750362210574369430588074678584053872339123600377740796907918824308876773112253989966339956888931031) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G035082P02AtanSeries.lo = N3.frac (119956855830814173725073969912722183961781621995177849715165883541536710212357323390837278632641081917002981896481255098357166499268706783436685900283749496105) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2fcfe3260be6dac1
  have hBridge52 : q11EdgeS004G035082P02AtanSeries.hi = N3.frac (119956855833939044084799358096964679968285295737391990826821750362210574369430588074678584053872339123600377740796907918824308876773112253989966339956888931031) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_470728266f790e4f
  have hInt53 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (119956855830814173725073969912722183961781621995177849715165883541536710212357323390837278632641081917002981896481255098357166499268706783436685900283749496105 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (119956855830814173725073969912722183961781621995177849715165883541536710212357323390837278632641081917002981896481255098357166499268706783436685900283749496105 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G035082P02AtanDown * q11EdgeS004G035082P02AtanH0) - ((q11EdgeS004G035082P02AtanDown * q11EdgeS004G035082P02AtanP6) / (13 : Rat))) = q11EdgeS004G035082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (119956855833939044084799358096964679968285295737391990826821750362210574369430588074678584053872339123600377740796907918824308876773112253989966339956888931031 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (119956855833939044084799358096964679968285295737391990826821750362210574369430588074678584053872339123600377740796907918824308876773112253989966339956888931031 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G035082P02AtanDown * q11EdgeS004G035082P02AtanH0) + ((q11EdgeS004G035082P02AtanDown * q11EdgeS004G035082P02AtanP6) / (13 : Rat))) + (q11EdgeS004G035082P02AtanUp - q11EdgeS004G035082P02AtanDown)) = q11EdgeS004G035082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f5be686f15bc8eb9 : q11EdgeS004G035082P02AtanShifted.lo = N3.frac (1111468344331539992731028406013331941707904496333536430258196876585685743858386263314027004134166902227509219616364252751770520993819376621989055353738924836262816430599011901) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G035082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e89d868559f0c9f4 : q11EdgeS004G035082P02AtanShifted.hi = N3.frac (1111468344333030047034751369066624152367337916081916318037861497551832016763008910430289282588242612553076816502267950159127393162053172570018029884277005821882453586684838339) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G035082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082P02AtanShifted_exact : atanS q11EdgeS004G035082P02AtanReduced = q11EdgeS004G035082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G035082P02AtanReduced q11EdgeS004G035082P02AtanRatio q11EdgeS004G035082P02AtanIndex q11EdgeS004G035082P02AtanSeries q11EdgeS004G035082P02AtanShifted
    q11EdgeS004G035082P02AtanIndex_exact q11EdgeS004G035082P02AtanRatio_exact q11EdgeS004G035082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G035082P02AtanSeries.lo = N3.frac (119956855830814173725073969912722183961781621995177849715165883541536710212357323390837278632641081917002981896481255098357166499268706783436685900283749496105) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2fcfe3260be6dac1
  have hBridge9 : q11EdgeS004G035082P02AtanSeries.hi = N3.frac (119956855833939044084799358096964679968285295737391990826821750362210574369430588074678584053872339123600377740796907918824308876773112253989966339956888931031) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_470728266f790e4f
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((643501108793284386802 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (119956855830814173725073969912722183961781621995177849715165883541536710212357323390837278632641081917002981896481255098357166499268706783436685900283749496105 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1111468344331539992731028406013331941707904496333536430258196876585685743858386263314027004134166902227509219616364252751770520993819376621989055353738924836262816430599011901 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G035082P02AtanSeries.lo) = N3.frac (1111468344331539992731028406013331941707904496333536430258196876585685743858386263314027004134166902227509219616364252751770520993819376621989055353738924836262816430599011901) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((643501108793284386803 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (119956855833939044084799358096964679968285295737391990826821750362210574369430588074678584053872339123600377740796907918824308876773112253989966339956888931031 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1111468344333030047034751369066624152367337916081916318037861497551832016763008910430289282588242612553076816502267950159127393162053172570018029884277005821882453586684838339 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G035082P02AtanSeries.hi) = N3.frac (1111468344333030047034751369066624152367337916081916318037861497551832016763008910430289282588242612553076816502267950159127393162053172570018029884277005821882453586684838339) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G035082P02AtanShifted.lo = N3.frac (1111468344331539992731028406013331941707904496333536430258196876585685743858386263314027004134166902227509219616364252751770520993819376621989055353738924836262816430599011901) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f5be686f15bc8eb9
  have hBridge21 : q11EdgeS004G035082P02AtanShifted.hi = N3.frac (1111468344333030047034751369066624152367337916081916318037861497551832016763008910430289282588242612553076816502267950159127393162053172570018029884277005821882453586684838339) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e89d868559f0c9f4
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (1111468344331539992731028406013331941707904496333536430258196876585685743858386263314027004134166902227509219616364252751770520993819376621989055353738924836262816430599011901 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1111468344331539992731028406013331941707904496333536430258196876585685743858386263314027004134166902227509219616364252751770520993819376621989055353738924836262816430599011901 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G035082P02AtanSeries.lo) = q11EdgeS004G035082P02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (1111468344333030047034751369066624152367337916081916318037861497551832016763008910430289282588242612553076816502267950159127393162053172570018029884277005821882453586684838339 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1111468344333030047034751369066624152367337916081916318037861497551832016763008910430289282588242612553076816502267950159127393162053172570018029884277005821882453586684838339 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G035082P02AtanSeries.hi) = q11EdgeS004G035082P02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G035082P02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_d8ad4829f27365c6 : q11EdgeS004G035082P02AtanPositive.lo = N3.frac (1462017542162580722962245145140642342847043507688297743949669872078458778146402384304000267156189315389887275275271282553120297444583726919660167002235765749615870827998051901) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G035082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c1499eb1de2c078b : q11EdgeS004G035082P02AtanPositive.hi = N3.frac (1462017542164070777274159768190194648536184934652988698607756639764827820686706968068923120435767723789050255567220555113747263539846741945389707717279924931351462624376291779) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G035082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082P02AtanPositive_exact : atanP q11EdgeS004G035082P02AtanMagnitude = q11EdgeS004G035082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G035082P02AtanMagnitude q11EdgeS004G035082P02AtanReduced q11EdgeS004G035082P02AtanShifted q11EdgeS004G035082P02AtanPositive
    q11EdgeS004G035082P02AtanReduced_exact q11EdgeS004G035082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G035082P02AtanMagnitude = N3.frac (1311910864615327829) (1057456019375000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1057456019375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1057456019374999999 rfl
  have hInt7 : (1 : Int) * 1057456019375000000 < (1311910864615327829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 254454845240327828 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G035082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G035082P02AtanShifted.lo = N3.frac (1111468344331539992731028406013331941707904496333536430258196876585685743858386263314027004134166902227509219616364252751770520993819376621989055353738924836262816430599011901) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f5be686f15bc8eb9
  have hBridge24 : q11EdgeS004G035082P02AtanShifted.hi = N3.frac (1111468344333030047034751369066624152367337916081916318037861497551832016763008910430289282588242612553076816502267950159127393162053172570018029884277005821882453586684838339) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e89d868559f0c9f4
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (1111468344333030047034751369066624152367337916081916318037861497551832016763008910430289282588242612553076816502267950159127393162053172570018029884277005821882453586684838339 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1462017542162580722962245145140642342847043507688297743949669872078458778146402384304000267156189315389887275275271282553120297444583726919660167002235765749615870827998051901 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G035082P02AtanShifted.hi) = N3.frac (1462017542162580722962245145140642342847043507688297743949669872078458778146402384304000267156189315389887275275271282553120297444583726919660167002235765749615870827998051901) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (1111468344331539992731028406013331941707904496333536430258196876585685743858386263314027004134166902227509219616364252751770520993819376621989055353738924836262816430599011901 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1462017542164070777274159768190194648536184934652988698607756639764827820686706968068923120435767723789050255567220555113747263539846741945389707717279924931351462624376291779 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G035082P02AtanShifted.lo) = N3.frac (1462017542164070777274159768190194648536184934652988698607756639764827820686706968068923120435767723789050255567220555113747263539846741945389707717279924931351462624376291779) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G035082P02AtanPositive.lo = N3.frac (1462017542162580722962245145140642342847043507688297743949669872078458778146402384304000267156189315389887275275271282553120297444583726919660167002235765749615870827998051901) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d8ad4829f27365c6
  have hBridge46 : q11EdgeS004G035082P02AtanPositive.hi = N3.frac (1462017542164070777274159768190194648536184934652988698607756639764827820686706968068923120435767723789050255567220555113747263539846741945389707717279924931351462624376291779) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c1499eb1de2c078b
  have hInt47 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (1462017542162580722962245145140642342847043507688297743949669872078458778146402384304000267156189315389887275275271282553120297444583726919660167002235765749615870827998051901 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1462017542162580722962245145140642342847043507688297743949669872078458778146402384304000267156189315389887275275271282553120297444583726919660167002235765749615870827998051901 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G035082P02AtanShifted.hi) = q11EdgeS004G035082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (1462017542164070777274159768190194648536184934652988698607756639764827820686706968068923120435767723789050255567220555113747263539846741945389707717279924931351462624376291779 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1462017542164070777274159768190194648536184934652988698607756639764827820686706968068923120435767723789050255567220555113747263539846741945389707717279924931351462624376291779 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G035082P02AtanShifted.lo) = q11EdgeS004G035082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G035082P02AtanValue_exact : atanI q11EdgeS004G035082P02AtanArgument = q11EdgeS004G035082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G035082P02AtanArgument q11EdgeS004G035082P02AtanMagnitude q11EdgeS004G035082P02AtanPositive q11EdgeS004G035082P02AtanValue
    q11EdgeS004G035082P02AtanMagnitude_exact q11EdgeS004G035082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G035082P02AtanArgument = N3.frac (1311910864615327829) (1057456019375000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1057456019375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1057456019374999999 rfl
  have hInt7 : (0 : Int) * 1057456019375000000 ≤ (1311910864615327829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1311910864615327829 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G035082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G035082P02AtanPositive.lo = N3.frac (1462017542162580722962245145140642342847043507688297743949669872078458778146402384304000267156189315389887275275271282553120297444583726919660167002235765749615870827998051901) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d8ad4829f27365c6
  have hBridge10 : q11EdgeS004G035082P02AtanPositive.hi = N3.frac (1462017542164070777274159768190194648536184934652988698607756639764827820686706968068923120435767723789050255567220555113747263539846741945389707717279924931351462624376291779) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c1499eb1de2c078b
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (981184087446 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (1462017542162580722962245145140642342847043507688297743949669872078458778146402384304000267156189315389887275275271282553120297444583726919660167002235765749615870827998051901 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 572819023358796050069662522921105719833003513198198362409977873333842094069163469376797348048267616088759453639767474815066920886065530088076286016840132815890961025441202176 rfl
  have hInt13 : (1462017542162580722962245145140642342847043507688297743949669872078458778146402384304000267156189315389887275275271282553120297444583726919660167002235765749615870827998051901 : Int) * 1099511627776 < ((981184087446 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1065512975893222955871938920341107655851425830846355564726409456398272871031376145342279333160847414565259331766076340725046316015150109135114642041642555184109038974558797823 rfl
  have hBridge14 : (rdn q11EdgeS004G035082P02AtanPositive.lo) = N3.frac (981184087446) 1099511627776 := root129_rdn_cert (981184087446 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((981184087448 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (1462017542164070777274159768190194648536184934652988698607756639764827820686706968068923120435767723789050255567220555113747263539846741945389707717279924931351462624376291779 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 572819066074671864478765815980728153971344602050035895959573954146610111173092795149396504826151402155293049387970797797954017774283724391955791589714189686401430671016853503 rfl
  have hInt17 : (1462017542164070777274159768190194648536184934652988698607756639764827820686706968068923120435767723789050255567220555113747263539846741945389707717279924931351462624376291779 : Int) * 1099511627776 ≤ (981184087448 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1065512933177347141462835627281485221713084741994518031176813375585504853927446819569680176382963628498725736017873017742159219126931914831235136468768498313598569328983146496 rfl
  have hBridge18 : (rup q11EdgeS004G035082P02AtanPositive.hi) = N3.frac (981184087448) 1099511627776 := root129_rup_cert (981184087448 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G035082P02AtanValue.lo = N3.frac (490592043723) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G035082P02AtanValue.hi = N3.frac (122648010931) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (981184087446 : Int) * 549755813888 = (490592043723 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G035082P02AtanPositive.lo) = q11EdgeS004G035082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (981184087448 : Int) * 137438953472 = (122648010931 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G035082P02AtanPositive.hi) = q11EdgeS004G035082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G035082P02 : EV := ⟨⟨((128833710153 : Rat) / 549755813888), ((128833710157 : Rat) / 549755813888)⟩, ⟨((64460560095 : Rat) / 137438953472), ((128921120191 : Rat) / 274877906944)⟩, ⟨((490592043723 : Rat) / 549755813888), ((122648010931 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS004G035082P02AtU_exact : edge q11EdgeS004G035082P02U q11EdgeS004G035082Y = q11EdgeS004G035082P02 := by
  refine q11Edge082_exact q11EdgeS004G035082P02U q11EdgeS004G035082Y q11EdgeS004G035082P02LogArgument q11EdgeS004G035082P02AtanArgument q11EdgeS004G035082P02LogValue q11EdgeS004G035082P02AtanValue q11EdgeS004G035082P02
    q11EdgeS004G035082P02LogArgument_exact q11EdgeS004G035082P02AtanArgument_exact q11EdgeS004G035082P02LogValue_exact q11EdgeS004G035082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G035082P02U = N3.frac (1311910864615327829) (1054187765894605000) := rfl
  have hBridge5 : q11EdgeS004G035082Y = N3.frac (211491203875000) (210837553178921) := rfl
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
  have hInt17 : 0 < (1054187765894605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1054187765894604999 rfl
  have hInt18 : (0 : Int) * 1054187765894605000 ≤ (1311910864615327829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1311910864615327829 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G035082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (210837553178921 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 210837553178920 rfl
  have hInt22 : (0 : Int) * 210837553178921 ≤ (211491203875000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 211491203875000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G035082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G035082P02LogValue.lo = N3.frac (64460560095) (68719476736) := rfl
  have hBridge25 : q11EdgeS004G035082P02LogValue.hi = N3.frac (128921120191) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (64460560095 : Int) * (137438953472 : Int) = (64460560095 : Int) * 2 * 68719476736 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082P02LogValue.lo) = N3.frac (64460560095) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (128921120191 : Int) * (274877906944 : Int) = (128921120191 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082P02LogValue.hi) = N3.frac (128921120191) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G035082P02AtanValue.lo = N3.frac (490592043723) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G035082P02AtanValue.hi = N3.frac (122648010931) (137438953472) := rfl
  have hInt38 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((64460560095 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-72978393377 : Int) * 137438953472 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082P02LogValue.lo) - (1 : Rat)) = N3.frac (-72978393377) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1054187765894605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (144886463307540245050818560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1311910864615327829 : Int) * (-72978393377 : Int) * (144886463307540245050818560000 : Int) = (-95741147153457584088577388533 : Int) * 1054187765894605000 * 137438953472 := rfl
  have hBridge47 : (q11EdgeS004G035082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082P02LogValue.lo) - (1 : Rat))) = N3.frac (-95741147153457584088577388533) (144886463307540245050818560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (210837553178921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (14488646330754024505081856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (211491203875000 : Int) * (490592043723 : Int) * (14488646330754024505081856 : Int) = (12969487742309238378328125 : Int) * 210837553178921 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G035082Y * q11EdgeS004G035082P02AtanValue.lo) = N3.frac (12969487742309238378328125) (14488646330754024505081856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (144886463307540245050818560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (14488646330754024505081856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (144886463307540245050818560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-95741147153457584088577388533 : Int) * 14488646330754024505081856 + (12969487742309238378328125 : Int) * 144886463307540245050818560000) * (144886463307540245050818560000 : Int) = (33953730269634799694703861467 : Int) * 144886463307540245050818560000 * 14488646330754024505081856 := rfl
  have hBridge57 : ((q11EdgeS004G035082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G035082Y * q11EdgeS004G035082P02AtanValue.lo)) = N3.frac (33953730269634799694703861467) (144886463307540245050818560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((128921120191 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-145956786753 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082P02LogValue.hi) - (1 : Rat)) = N3.frac (-145956786753) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1054187765894605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (289772926615080490101637120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1311910864615327829 : Int) * (-145956786753 : Int) * (289772926615080490101637120000 : Int) = (-191482294305603257312539449237 : Int) * 1054187765894605000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS004G035082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082P02LogValue.hi) - (1 : Rat))) = N3.frac (-191482294305603257312539449237) (289772926615080490101637120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (210837553178921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (3622161582688506126270464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (211491203875000 : Int) * (122648010931 : Int) * (3622161582688506126270464 : Int) = (3242371935583918694703125 : Int) * 210837553178921 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS004G035082Y * q11EdgeS004G035082P02AtanValue.hi) = N3.frac (3242371935583918694703125) (3622161582688506126270464) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (289772926615080490101637120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (3622161582688506126270464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (289772926615080490101637120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-191482294305603257312539449237 : Int) * 3622161582688506126270464 + (3242371935583918694703125 : Int) * 289772926615080490101637120000) * (289772926615080490101637120000 : Int) = (67907460541110238263710550763 : Int) * 289772926615080490101637120000 * 3622161582688506126270464 := rfl
  have hBridge77 : ((q11EdgeS004G035082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G035082Y * q11EdgeS004G035082P02AtanValue.hi)) = N3.frac (67907460541110238263710550763) (289772926615080490101637120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (144886463307540245050818560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (257667420306 : Int) * 144886463307540245050818560000 ≤ (33953730269634799694703861467 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 119582736860048338988293947392 rfl
  have hInt80 : (33953730269634799694703861467 : Int) * 1099511627776 < ((257667420306 : Int)+1) * 144886463307540245050818560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25303726447491906062524612607 rfl
  have hBridge81 : (rdn ((q11EdgeS004G035082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G035082Y * q11EdgeS004G035082P02AtanValue.lo))) = N3.frac (257667420306) 1099511627776 := root129_rdn_cert (257667420306 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (289772926615080490101637120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((257667420314 : Int)-1) * 289772926615080490101637120000 < (67907460541110238263710550763 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 234558832247019730688790233087 rfl
  have hInt84 : (67907460541110238263710550763 : Int) * 1099511627776 ≤ (257667420314 : Int) * 289772926615080490101637120000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 55214094368060759412846886912 rfl
  have hBridge85 : (rup ((q11EdgeS004G035082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G035082Y * q11EdgeS004G035082P02AtanValue.hi))) = N3.frac (257667420314) 1099511627776 := root129_rup_cert (257667420314 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G035082P02.g.lo = N3.frac (128833710153) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (257667420306 : Int) * 549755813888 = (128833710153 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G035082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G035082Y * q11EdgeS004G035082P02AtanValue.lo))) = q11EdgeS004G035082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G035082P02.g.hi = N3.frac (128833710157) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (257667420314 : Int) * 549755813888 = (128833710157 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G035082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G035082Y * q11EdgeS004G035082P02AtanValue.hi))) = q11EdgeS004G035082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G035082P02.l.lo = N3.frac (64460560095) (137438953472) := rfl
  have hInt97 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (64460560095 : Int) * 137438953472 = (64460560095 : Int) * 137438953472 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082P02LogValue.lo) = q11EdgeS004G035082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G035082P02.l.hi = N3.frac (128921120191) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (128921120191 : Int) * 274877906944 = (128921120191 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082P02LogValue.hi) = q11EdgeS004G035082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G035082P02.a.lo = N3.frac (490592043723) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (490592043723 : Int) * 549755813888 = (490592043723 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G035082P02AtanValue.lo = q11EdgeS004G035082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G035082P02.a.hi = N3.frac (122648010931) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (122648010931 : Int) * 137438953472 = (122648010931 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS004G035082P02AtanValue.hi = q11EdgeS004G035082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G035082P02_exact : edge (q11EdgeS004G035082X - pinnedEdge 2) q11EdgeS004G035082Y = q11EdgeS004G035082P02 := by
  rw [q11EdgeS004G035082P02U_exact]
  exact q11EdgeS004G035082P02AtU_exact

end Li2Lean.P0.Q11Data
end
