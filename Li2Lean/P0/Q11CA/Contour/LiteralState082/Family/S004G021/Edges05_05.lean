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
def q11EdgeS004G021082P05U : Rat := ((856465453399284898957 : Rat) / 723185277605067402500)
def q11EdgeS004G021082P05LogArgument : Rat := ((1055341456796901381288367145577101699687849 : Rat) / 522996945744718403527372546568097006250000)
def q11EdgeS004G021082P05AtanArgument : Rat := ((856465453399284898957 : Rat) / 567281573762500000000)
theorem q11EdgeS004G021082P05U_exact : q11EdgeS004G021082X - pinnedEdge 5 = q11EdgeS004G021082P05U := by
  have hBridge1 : q11EdgeS004G021082X = N3.frac (2978505142607437752289) (1446370555210134805000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1446370555210134805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (723185277605067402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((2978505142607437752289 : Int) * 32 - (28 : Int) * 1446370555210134805000) * (723185277605067402500 : Int) = (856465453399284898957 : Int) * 1446370555210134805000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G021082X - pinnedEdge 5) = N3.frac (856465453399284898957) (723185277605067402500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G021082P05U = N3.frac (856465453399284898957) (723185277605067402500) := rfl
  have hInt9 : (723185277605067402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (723185277605067402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (856465453399284898957 : Int) * 723185277605067402500 = (856465453399284898957 : Int) * 723185277605067402500 := rfl
  have hBridge12 : (q11EdgeS004G021082X - pinnedEdge 5) = q11EdgeS004G021082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G021082P05LogArgument_exact : q11EdgeS004G021082P05U ^ 2 + q11EdgeS004G021082Y ^ 2 = q11EdgeS004G021082P05LogArgument := by
  have hBridge1 : q11EdgeS004G021082P05U = N3.frac (856465453399284898957) (723185277605067402500) := rfl
  have hInt2 : (723185277605067402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (723185277605067402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (522996945744718403527372546568097006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (856465453399284898957 : Int) * (856465453399284898957 : Int) * (522996945744718403527372546568097006250000 : Int) = (733533072866442652881960895577101699687849 : Int) * 723185277605067402500 * 723185277605067402500 := rfl
  have hBridge6 : (q11EdgeS004G021082P05U * q11EdgeS004G021082P05U) = N3.frac (733533072866442652881960895577101699687849) (522996945744718403527372546568097006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P05U ^ 2) = (q11EdgeS004G021082P05U * q11EdgeS004G021082P05U) := pow_two q11EdgeS004G021082P05U
  have hBridge8 : (q11EdgeS004G021082P05U ^ 2) = N3.frac (733533072866442652881960895577101699687849) (522996945744718403527372546568097006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082Y = N3.frac (226912629505000000) (289274111042026961) := rfl
  have hInt10 : (289274111042026961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (289274111042026961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (83679511319154944564379607450895521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (226912629505000000 : Int) * (226912629505000000 : Int) * (83679511319154944564379607450895521 : Int) = (51489341428873396545025000000000000 : Int) * 289274111042026961 * 289274111042026961 := rfl
  have hBridge14 : (q11EdgeS004G021082Y * q11EdgeS004G021082Y) = N3.frac (51489341428873396545025000000000000) (83679511319154944564379607450895521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G021082Y ^ 2) = (q11EdgeS004G021082Y * q11EdgeS004G021082Y) := pow_two q11EdgeS004G021082Y
  have hBridge16 : (q11EdgeS004G021082Y ^ 2) = N3.frac (51489341428873396545025000000000000) (83679511319154944564379607450895521) := hBridge15.trans hBridge14
  have hInt17 : (522996945744718403527372546568097006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (83679511319154944564379607450895521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (522996945744718403527372546568097006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((733533072866442652881960895577101699687849 : Int) * 83679511319154944564379607450895521 + (51489341428873396545025000000000000 : Int) * 522996945744718403527372546568097006250000) * (522996945744718403527372546568097006250000 : Int) = (1055341456796901381288367145577101699687849 : Int) * 522996945744718403527372546568097006250000 * 83679511319154944564379607450895521 := rfl
  have hBridge21 : ((q11EdgeS004G021082P05U ^ 2) + (q11EdgeS004G021082Y ^ 2)) = N3.frac (1055341456796901381288367145577101699687849) (522996945744718403527372546568097006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G021082P05LogArgument = N3.frac (1055341456796901381288367145577101699687849) (522996945744718403527372546568097006250000) := rfl
  have hInt23 : (522996945744718403527372546568097006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (522996945744718403527372546568097006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1055341456796901381288367145577101699687849 : Int) * 522996945744718403527372546568097006250000 = (1055341456796901381288367145577101699687849 : Int) * 522996945744718403527372546568097006250000 := rfl
  have hBridge26 : ((q11EdgeS004G021082P05U ^ 2) + (q11EdgeS004G021082Y ^ 2)) = q11EdgeS004G021082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G021082P05AtanArgument_exact : q11EdgeS004G021082P05U / q11EdgeS004G021082Y = q11EdgeS004G021082P05AtanArgument := by
  have hBridge1 : q11EdgeS004G021082P05U = N3.frac (856465453399284898957) (723185277605067402500) := rfl
  have hBridge2 : q11EdgeS004G021082Y = N3.frac (226912629505000000) (289274111042026961) := rfl
  have hInt3 : (723185277605067402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (289274111042026961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (567281573762500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (226912629505000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (856465453399284898957 : Int) * 289274111042026961 * (567281573762500000000 : Int) = (856465453399284898957 : Int) * 723185277605067402500 * (226912629505000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G021082P05U / q11EdgeS004G021082Y) = N3.frac (856465453399284898957) (567281573762500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G021082P05AtanArgument = N3.frac (856465453399284898957) (567281573762500000000) := rfl
  have hInt10 : (567281573762500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (567281573762500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (856465453399284898957 : Int) * 567281573762500000000 = (856465453399284898957 : Int) * 567281573762500000000 := rfl
  have hBridge13 : (q11EdgeS004G021082P05U / q11EdgeS004G021082Y) = q11EdgeS004G021082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G021082P05LogK : Int := 1
def q11EdgeS004G021082P05LogDown : Rat := ((554668728213 : Rat) / 549755813888)
def q11EdgeS004G021082P05LogUp : Rat := ((1109337456427 : Rat) / 1099511627776)
def q11EdgeS004G021082P05LogY : Rat := ((4912914325 : Rat) / 1104424542101)
theorem q11EdgeS004G021082P05LogK_exact : logRed q11EdgeS004G021082P05LogArgument = q11EdgeS004G021082P05LogK := by
  have hBridge1 : q11EdgeS004G021082P05LogArgument = N3.frac (1055341456796901381288367145577101699687849) (522996945744718403527372546568097006250000) := rfl
  have hInt2 : (522996945744718403527372546568097006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (87949779396197086913101666382053607314649 : Int) * 1055341456796901381288367145577101699687849 + (-177471492076846546397279593276885622564868 : Int) * 522996945744718403527372546568097006250000 = 1 := rfl
  have hBridge4 : q11EdgeS004G021082P05LogArgument.num = (1055341456796901381288367145577101699687849 : Int) ∧ q11EdgeS004G021082P05LogArgument.den = (522996945744718403527372546568097006250000 : Nat) := N3.canonical hInt2 (87949779396197086913101666382053607314649) (-177471492076846546397279593276885622564868) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 1055341456796901381288367145577101699687849 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1055341456796901381288367145577101699687849 : Nat) < 2 ^ (139 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1055341456796901381288367145577101699687849 = 139 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 522996945744718403527372546568097006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (522996945744718403527372546568097006250000 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 522996945744718403527372546568097006250000 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (522996945744718403527372546568097006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1045993891489436807054745093136194012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1055341456796901381288367145577101699687849 : Int) * 1 * (1045993891489436807054745093136194012500000 : Int) = (1055341456796901381288367145577101699687849 : Int) * 522996945744718403527372546568097006250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G021082P05LogArgument / pow2z (1 : Int)) = N3.frac (1055341456796901381288367145577101699687849) (1045993891489436807054745093136194012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1045993891489436807054745093136194012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1045993891489436807054745093136194012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1055341456796901381288367145577101699687849 : Int) * 3 ≤ (4 : Int) * 1045993891489436807054745093136194012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1017951195567043084353878935813470950936453 rfl
  have hBridge42 : (q11EdgeS004G021082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1045993891489436807054745093136194012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1045993891489436807054745093136194012499999 rfl
  have hInt45 : (2 : Int) * 1045993891489436807054745093136194012500000 ≤ (1055341456796901381288367145577101699687849 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1074036587411830529755611250458917074063547 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G021082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (139 : Int) - 138 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G021082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G021082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1055341456796901381288367145577101699687849 : Int) - (Nat.log2 522996945744718403527372546568097006250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G021082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G021082P05LogDown_exact : rdn (q11EdgeS004G021082P05LogArgument / pow2z q11EdgeS004G021082P05LogK) = q11EdgeS004G021082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G021082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G021082P05LogK]
  have hBridge8 : pow2z q11EdgeS004G021082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082P05LogArgument = N3.frac (1055341456796901381288367145577101699687849) (522996945744718403527372546568097006250000) := rfl
  have hInt10 : (522996945744718403527372546568097006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1045993891489436807054745093136194012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1055341456796901381288367145577101699687849 : Int) * 1 * (1045993891489436807054745093136194012500000 : Int) = (1055341456796901381288367145577101699687849 : Int) * 522996945744718403527372546568097006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G021082P05LogArgument / pow2z q11EdgeS004G021082P05LogK) = N3.frac (1055341456796901381288367145577101699687849) (1045993891489436807054745093136194012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1045993891489436807054745093136194012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1109337456426 : Int) * 1045993891489436807054745093136194012500000 ≤ (1055341456796901381288367145577101699687849 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 230940587941534133087911710882315753093824 rfl
  have hInt18 : (1055341456796901381288367145577101699687849 : Int) * 1099511627776 < ((1109337456426 : Int)+1) * 1045993891489436807054745093136194012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 815053303547902673966833382253878259406175 rfl
  have hBridge19 : (rdn (q11EdgeS004G021082P05LogArgument / pow2z q11EdgeS004G021082P05LogK)) = N3.frac (1109337456426) 1099511627776 := root129_rdn_cert (1109337456426 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G021082P05LogDown = N3.frac (554668728213) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1109337456426 : Int) * 549755813888 = (554668728213 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G021082P05LogArgument / pow2z q11EdgeS004G021082P05LogK)) = q11EdgeS004G021082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G021082P05LogUp_exact : rup (q11EdgeS004G021082P05LogArgument / pow2z q11EdgeS004G021082P05LogK) = q11EdgeS004G021082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G021082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G021082P05LogK]
  have hBridge8 : pow2z q11EdgeS004G021082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082P05LogArgument = N3.frac (1055341456796901381288367145577101699687849) (522996945744718403527372546568097006250000) := rfl
  have hInt10 : (522996945744718403527372546568097006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1045993891489436807054745093136194012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1055341456796901381288367145577101699687849 : Int) * 1 * (1045993891489436807054745093136194012500000 : Int) = (1055341456796901381288367145577101699687849 : Int) * 522996945744718403527372546568097006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G021082P05LogArgument / pow2z q11EdgeS004G021082P05LogK) = N3.frac (1055341456796901381288367145577101699687849) (1045993891489436807054745093136194012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1045993891489436807054745093136194012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1109337456427 : Int)-1) * 1045993891489436807054745093136194012500000 < (1055341456796901381288367145577101699687849 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 230940587941534133087911710882315753093823 rfl
  have hInt18 : (1055341456796901381288367145577101699687849 : Int) * 1099511627776 ≤ (1109337456427 : Int) * 1045993891489436807054745093136194012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 815053303547902673966833382253878259406176 rfl
  have hBridge19 : (rup (q11EdgeS004G021082P05LogArgument / pow2z q11EdgeS004G021082P05LogK)) = N3.frac (1109337456427) 1099511627776 := root129_rup_cert (1109337456427 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G021082P05LogUp = N3.frac (1109337456427) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1109337456427 : Int) * 1099511627776 = (1109337456427 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G021082P05LogArgument / pow2z q11EdgeS004G021082P05LogK)) = q11EdgeS004G021082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G021082P05LogY_exact : logCoordinate q11EdgeS004G021082P05LogDown = q11EdgeS004G021082P05LogY := by
  have hBridge1 : q11EdgeS004G021082P05LogDown = N3.frac (554668728213) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((554668728213 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (4912914325 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G021082P05LogDown - (1 : Rat)) = N3.frac (4912914325) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((554668728213 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1104424542101 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G021082P05LogDown + (1 : Rat)) = N3.frac (1104424542101) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1104424542101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1104424542101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4912914325 : Int) * 549755813888 * (1104424542101 : Int) = (4912914325 : Int) * 549755813888 * (1104424542101 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G021082P05LogDown - (1 : Rat)) / (q11EdgeS004G021082P05LogDown + (1 : Rat))) = N3.frac (4912914325) (1104424542101) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G021082P05LogDown = ((q11EdgeS004G021082P05LogDown - (1 : Rat)) / (q11EdgeS004G021082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G021082P05LogDown = N3.frac (4912914325) (1104424542101) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G021082P05LogY = N3.frac (4912914325) (1104424542101) := rfl
  have hInt23 : (1104424542101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1104424542101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4912914325 : Int) * 1104424542101 = (4912914325 : Int) * 1104424542101 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G021082P05LogDown = q11EdgeS004G021082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G021082P05LogH0 : Rat := ((170099838831512360887849609490724893009246907016397701057127006920078899177780434236024763192894548901866158518907840191188 : Rat) / 170098716835734007168045800275119240554280089878154773971507570854955210862449554283389342295097052392132141472771903873063)
def q11EdgeS004G021082P05LogH1 : Rat := ((46485000666968930187640745762458457561096068075581604783530692870777750405254432072090505721596821 : Rat) / 139453346259108272027830832881021765639689016609997523841334723085312085888508068524283643508458463)
def q11EdgeS004G021082P05LogH2 : Rat := ((114330731144988042124967458902175227253865120978166512258199617458120179488 : Rat) / 571645575717162308075794282867021378114401999465059205263150471166321819315)
def q11EdgeS004G021082P05LogH3 : Rat := ((13390395015425911463822528925067881277969902798109 : Rat) / 93731322482528865350470766725618270618683627589263)
def q11EdgeS004G021082P05LogH4 : Rat := ((1219773317426320168026076 : Rat) / 10977782122755031693447809)
def q11EdgeS004G021082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G021082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G021082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G021082P05LogP1 : Rat := ((24136727164790205625 : Rat) / 1219753569195003521494201)
def q11EdgeS004G021082P05LogP2 : Rat := ((582581598227521438044790619929781640625 : Rat) / 1487798769563950243658266138501877311407676628401)
def q11EdgeS004G021082P05LogP3 : Rat := ((14061613087645110201988918274902642847677673994943603515625 : Rat) / 1814747859419562882780299310688956755918736506238283191311588797353402601)
def q11EdgeS004G021082P05LogP4 : Rat := ((339401318593333209962550234638175168485425392935692589801352492993316650390625 : Rat) / 2213545178716004317902076712397170883169666930317421013354519414052572791881080452766407039816801)
def q11EdgeS004G021082P05LogP5 : Rat := ((8192037026257320789291270661117529535328599677638810913427433629302752038507981552982330322265625 : Rat) / 2699979632313238209016600004366972072290160156796107523357263029443733505753167528307767338017413530033843515440823871001)
def q11EdgeS004G021082P05LogP6 : Rat := ((197728962626632249687105340459399115571750650130266626443426964725300587591001171869488741132012457907199859619140625 : Rat) / 3293309793267885567658865295510835355333636523797061486249794928033795194142645577129971708167972485627089042631634043584099373729415392393565201)
theorem q11EdgeS004G021082P05LogH6_exact : hsum (q11EdgeS004G021082P05LogY ^ 2) 6 0 = q11EdgeS004G021082P05LogH6 := by
  have hBridge1 : q11EdgeS004G021082P05LogY = N3.frac (4912914325) (1104424542101) := rfl
  have hInt2 : (1104424542101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1104424542101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1219753569195003521494201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4912914325 : Int) * (4912914325 : Int) * (1219753569195003521494201 : Int) = (24136727164790205625 : Int) * 1104424542101 * 1104424542101 := rfl
  have hBridge6 : (q11EdgeS004G021082P05LogY * q11EdgeS004G021082P05LogY) = N3.frac (24136727164790205625) (1219753569195003521494201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P05LogY ^ 2) = (q11EdgeS004G021082P05LogY * q11EdgeS004G021082P05LogY) := pow_two q11EdgeS004G021082P05LogY
  have hBridge8 : (q11EdgeS004G021082P05LogY ^ 2) = N3.frac (24136727164790205625) (1219753569195003521494201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G021082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G021082P05LogH5_exact : hsum (q11EdgeS004G021082P05LogY ^ 2) 5 1 = q11EdgeS004G021082P05LogH5 := by
  have hBridge1 : q11EdgeS004G021082P05LogY = N3.frac (4912914325) (1104424542101) := rfl
  have hInt2 : (1104424542101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1104424542101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1219753569195003521494201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4912914325 : Int) * (4912914325 : Int) * (1219753569195003521494201 : Int) = (24136727164790205625 : Int) * 1104424542101 * 1104424542101 := rfl
  have hBridge6 : (q11EdgeS004G021082P05LogY * q11EdgeS004G021082P05LogY) = N3.frac (24136727164790205625) (1219753569195003521494201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P05LogY ^ 2) = (q11EdgeS004G021082P05LogY * q11EdgeS004G021082P05LogY) := pow_two q11EdgeS004G021082P05LogY
  have hBridge8 : (q11EdgeS004G021082P05LogY ^ 2) = N3.frac (24136727164790205625) (1219753569195003521494201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G021082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1219753569195003521494201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (24136727164790205625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1219753569195003521494201 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G021082P05LogY ^ 2) * q11EdgeS004G021082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G021082P05LogY ^ 2) * q11EdgeS004G021082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G021082P05LogY ^ 2) * q11EdgeS004G021082P05LogH6)) = q11EdgeS004G021082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G021082P05LogY ^ 2) 5 0 q11EdgeS004G021082P05LogH6 q11EdgeS004G021082P05LogH5 q11EdgeS004G021082P05LogH6_exact hBridge32
theorem q11EdgeS004G021082P05LogH4_exact : hsum (q11EdgeS004G021082P05LogY ^ 2) 4 2 = q11EdgeS004G021082P05LogH4 := by
  have hBridge1 : q11EdgeS004G021082P05LogY = N3.frac (4912914325) (1104424542101) := rfl
  have hInt2 : (1104424542101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1104424542101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1219753569195003521494201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4912914325 : Int) * (4912914325 : Int) * (1219753569195003521494201 : Int) = (24136727164790205625 : Int) * 1104424542101 * 1104424542101 := rfl
  have hBridge6 : (q11EdgeS004G021082P05LogY * q11EdgeS004G021082P05LogY) = N3.frac (24136727164790205625) (1219753569195003521494201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P05LogY ^ 2) = (q11EdgeS004G021082P05LogY * q11EdgeS004G021082P05LogY) := pow_two q11EdgeS004G021082P05LogY
  have hBridge8 : (q11EdgeS004G021082P05LogY ^ 2) = N3.frac (24136727164790205625) (1219753569195003521494201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082P05LogH4 = N3.frac (1219773317426320168026076) (10977782122755031693447809) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G021082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1219753569195003521494201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1219753569195003521494201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (24136727164790205625 : Int) * (1 : Int) * (1219753569195003521494201 : Int) = (2194247924071836875 : Int) * 1219753569195003521494201 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G021082P05LogY ^ 2) * q11EdgeS004G021082P05LogH5) = N3.frac (2194247924071836875) (1219753569195003521494201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1219753569195003521494201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10977782122755031693447809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1219753569195003521494201 + (2194247924071836875 : Int) * 9) * (10977782122755031693447809 : Int) = (1219773317426320168026076 : Int) * 9 * 1219753569195003521494201 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G021082P05LogY ^ 2) * q11EdgeS004G021082P05LogH5)) = N3.frac (1219773317426320168026076) (10977782122755031693447809) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10977782122755031693447809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10977782122755031693447809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1219773317426320168026076 : Int) * 10977782122755031693447809 = (1219773317426320168026076 : Int) * 10977782122755031693447809 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G021082P05LogY ^ 2) * q11EdgeS004G021082P05LogH5)) = q11EdgeS004G021082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G021082P05LogY ^ 2) 4 1 q11EdgeS004G021082P05LogH5 q11EdgeS004G021082P05LogH4 q11EdgeS004G021082P05LogH5_exact hBridge32
theorem q11EdgeS004G021082P05LogH3_exact : hsum (q11EdgeS004G021082P05LogY ^ 2) 3 3 = q11EdgeS004G021082P05LogH3 := by
  have hBridge1 : q11EdgeS004G021082P05LogY = N3.frac (4912914325) (1104424542101) := rfl
  have hInt2 : (1104424542101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1104424542101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1219753569195003521494201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4912914325 : Int) * (4912914325 : Int) * (1219753569195003521494201 : Int) = (24136727164790205625 : Int) * 1104424542101 * 1104424542101 := rfl
  have hBridge6 : (q11EdgeS004G021082P05LogY * q11EdgeS004G021082P05LogY) = N3.frac (24136727164790205625) (1219753569195003521494201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P05LogY ^ 2) = (q11EdgeS004G021082P05LogY * q11EdgeS004G021082P05LogY) := pow_two q11EdgeS004G021082P05LogY
  have hBridge8 : (q11EdgeS004G021082P05LogY ^ 2) = N3.frac (24136727164790205625) (1219753569195003521494201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082P05LogH3 = N3.frac (13390395015425911463822528925067881277969902798109) (93731322482528865350470766725618270618683627589263) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G021082P05LogH4 = N3.frac (1219773317426320168026076) (10977782122755031693447809) := rfl
  have hInt19 : (1219753569195003521494201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10977782122755031693447809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13390188926075552192924395246516895802669089655609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (24136727164790205625 : Int) * (1219773317426320168026076 : Int) * (13390188926075552192924395246516895802669089655609 : Int) = (29441335765610128304811221569353614401877500 : Int) * 1219753569195003521494201 * 10977782122755031693447809 := rfl
  have hBridge23 : ((q11EdgeS004G021082P05LogY ^ 2) * q11EdgeS004G021082P05LogH4) = N3.frac (29441335765610128304811221569353614401877500) (13390188926075552192924395246516895802669089655609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13390188926075552192924395246516895802669089655609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (93731322482528865350470766725618270618683627589263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13390188926075552192924395246516895802669089655609 + (29441335765610128304811221569353614401877500 : Int) * 7) * (93731322482528865350470766725618270618683627589263 : Int) = (13390395015425911463822528925067881277969902798109 : Int) * 7 * 13390188926075552192924395246516895802669089655609 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G021082P05LogY ^ 2) * q11EdgeS004G021082P05LogH4)) = N3.frac (13390395015425911463822528925067881277969902798109) (93731322482528865350470766725618270618683627589263) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (93731322482528865350470766725618270618683627589263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (93731322482528865350470766725618270618683627589263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13390395015425911463822528925067881277969902798109 : Int) * 93731322482528865350470766725618270618683627589263 = (13390395015425911463822528925067881277969902798109 : Int) * 93731322482528865350470766725618270618683627589263 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G021082P05LogY ^ 2) * q11EdgeS004G021082P05LogH4)) = q11EdgeS004G021082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G021082P05LogY ^ 2) 3 2 q11EdgeS004G021082P05LogH4 q11EdgeS004G021082P05LogH3 q11EdgeS004G021082P05LogH4_exact hBridge32
theorem q11EdgeS004G021082P05LogH2_exact : hsum (q11EdgeS004G021082P05LogY ^ 2) 2 4 = q11EdgeS004G021082P05LogH2 := by
  have hBridge1 : q11EdgeS004G021082P05LogY = N3.frac (4912914325) (1104424542101) := rfl
  have hInt2 : (1104424542101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1104424542101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1219753569195003521494201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4912914325 : Int) * (4912914325 : Int) * (1219753569195003521494201 : Int) = (24136727164790205625 : Int) * 1104424542101 * 1104424542101 := rfl
  have hBridge6 : (q11EdgeS004G021082P05LogY * q11EdgeS004G021082P05LogY) = N3.frac (24136727164790205625) (1219753569195003521494201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P05LogY ^ 2) = (q11EdgeS004G021082P05LogY * q11EdgeS004G021082P05LogY) := pow_two q11EdgeS004G021082P05LogY
  have hBridge8 : (q11EdgeS004G021082P05LogY ^ 2) = N3.frac (24136727164790205625) (1219753569195003521494201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082P05LogH2 = N3.frac (114330731144988042124967458902175227253865120978166512258199617458120179488) (571645575717162308075794282867021378114401999465059205263150471166321819315) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G021082P05LogH3 = N3.frac (13390395015425911463822528925067881277969902798109) (93731322482528865350470766725618270618683627589263) := rfl
  have hInt19 : (1219753569195003521494201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (93731322482528865350470766725618270618683627589263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (114329115143432461615158856573404275622880399893011841052630094233264363863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (24136727164790205625 : Int) * (13390395015425911463822528925067881277969902798109 : Int) * (114329115143432461615158856573404275622880399893011841052630094233264363863 : Int) = (323200311116101961720465754190326196944217030934241113904644971163125 : Int) * 1219753569195003521494201 * 93731322482528865350470766725618270618683627589263 := rfl
  have hBridge23 : ((q11EdgeS004G021082P05LogY ^ 2) * q11EdgeS004G021082P05LogH3) = N3.frac (323200311116101961720465754190326196944217030934241113904644971163125) (114329115143432461615158856573404275622880399893011841052630094233264363863) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (114329115143432461615158856573404275622880399893011841052630094233264363863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (571645575717162308075794282867021378114401999465059205263150471166321819315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 114329115143432461615158856573404275622880399893011841052630094233264363863 + (323200311116101961720465754190326196944217030934241113904644971163125 : Int) * 5) * (571645575717162308075794282867021378114401999465059205263150471166321819315 : Int) = (114330731144988042124967458902175227253865120978166512258199617458120179488 : Int) * 5 * 114329115143432461615158856573404275622880399893011841052630094233264363863 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G021082P05LogY ^ 2) * q11EdgeS004G021082P05LogH3)) = N3.frac (114330731144988042124967458902175227253865120978166512258199617458120179488) (571645575717162308075794282867021378114401999465059205263150471166321819315) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (571645575717162308075794282867021378114401999465059205263150471166321819315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (571645575717162308075794282867021378114401999465059205263150471166321819315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (114330731144988042124967458902175227253865120978166512258199617458120179488 : Int) * 571645575717162308075794282867021378114401999465059205263150471166321819315 = (114330731144988042124967458902175227253865120978166512258199617458120179488 : Int) * 571645575717162308075794282867021378114401999465059205263150471166321819315 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G021082P05LogY ^ 2) * q11EdgeS004G021082P05LogH3)) = q11EdgeS004G021082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G021082P05LogY ^ 2) 2 3 q11EdgeS004G021082P05LogH3 q11EdgeS004G021082P05LogH2 q11EdgeS004G021082P05LogH3_exact hBridge32
theorem q11EdgeS004G021082P05LogH1_exact : hsum (q11EdgeS004G021082P05LogY ^ 2) 1 5 = q11EdgeS004G021082P05LogH1 := by
  have hBridge1 : q11EdgeS004G021082P05LogY = N3.frac (4912914325) (1104424542101) := rfl
  have hInt2 : (1104424542101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1104424542101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1219753569195003521494201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4912914325 : Int) * (4912914325 : Int) * (1219753569195003521494201 : Int) = (24136727164790205625 : Int) * 1104424542101 * 1104424542101 := rfl
  have hBridge6 : (q11EdgeS004G021082P05LogY * q11EdgeS004G021082P05LogY) = N3.frac (24136727164790205625) (1219753569195003521494201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P05LogY ^ 2) = (q11EdgeS004G021082P05LogY * q11EdgeS004G021082P05LogY) := pow_two q11EdgeS004G021082P05LogY
  have hBridge8 : (q11EdgeS004G021082P05LogY ^ 2) = N3.frac (24136727164790205625) (1219753569195003521494201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082P05LogH1 = N3.frac (46485000666968930187640745762458457561096068075581604783530692870777750405254432072090505721596821) (139453346259108272027830832881021765639689016609997523841334723085312085888508068524283643508458463) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G021082P05LogH2 = N3.frac (114330731144988042124967458902175227253865120978166512258199617458120179488) (571645575717162308075794282867021378114401999465059205263150471166321819315) := rfl
  have hInt19 : (1219753569195003521494201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (571645575717162308075794282867021378114401999465059205263150471166321819315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (139453346259108272027830832881021765639689016609997523841334723085312085888508068524283643508458463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (24136727164790205625 : Int) * (114330731144988042124967458902175227253865120978166512258199617458120179488 : Int) * (139453346259108272027830832881021765639689016609997523841334723085312085888508068524283643508458463 : Int) = (551913932839511697134802117869014533062538915763503085785175673721775751742563995957885444000 : Int) * 1219753569195003521494201 * 571645575717162308075794282867021378114401999465059205263150471166321819315 := rfl
  have hBridge23 : ((q11EdgeS004G021082P05LogY ^ 2) * q11EdgeS004G021082P05LogH2) = N3.frac (551913932839511697134802117869014533062538915763503085785175673721775751742563995957885444000) (139453346259108272027830832881021765639689016609997523841334723085312085888508068524283643508458463) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (139453346259108272027830832881021765639689016609997523841334723085312085888508068524283643508458463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (139453346259108272027830832881021765639689016609997523841334723085312085888508068524283643508458463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 139453346259108272027830832881021765639689016609997523841334723085312085888508068524283643508458463 + (551913932839511697134802117869014533062538915763503085785175673721775751742563995957885444000 : Int) * 3) * (139453346259108272027830832881021765639689016609997523841334723085312085888508068524283643508458463 : Int) = (46485000666968930187640745762458457561096068075581604783530692870777750405254432072090505721596821 : Int) * 3 * 139453346259108272027830832881021765639689016609997523841334723085312085888508068524283643508458463 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G021082P05LogY ^ 2) * q11EdgeS004G021082P05LogH2)) = N3.frac (46485000666968930187640745762458457561096068075581604783530692870777750405254432072090505721596821) (139453346259108272027830832881021765639689016609997523841334723085312085888508068524283643508458463) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (139453346259108272027830832881021765639689016609997523841334723085312085888508068524283643508458463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (139453346259108272027830832881021765639689016609997523841334723085312085888508068524283643508458463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (46485000666968930187640745762458457561096068075581604783530692870777750405254432072090505721596821 : Int) * 139453346259108272027830832881021765639689016609997523841334723085312085888508068524283643508458463 = (46485000666968930187640745762458457561096068075581604783530692870777750405254432072090505721596821 : Int) * 139453346259108272027830832881021765639689016609997523841334723085312085888508068524283643508458463 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G021082P05LogY ^ 2) * q11EdgeS004G021082P05LogH2)) = q11EdgeS004G021082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G021082P05LogY ^ 2) 1 4 q11EdgeS004G021082P05LogH2 q11EdgeS004G021082P05LogH1 q11EdgeS004G021082P05LogH2_exact hBridge32
theorem q11EdgeS004G021082P05LogH0_exact : hsum (q11EdgeS004G021082P05LogY ^ 2) 0 6 = q11EdgeS004G021082P05LogH0 := by
  have hBridge1 : q11EdgeS004G021082P05LogY = N3.frac (4912914325) (1104424542101) := rfl
  have hInt2 : (1104424542101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1104424542101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1219753569195003521494201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4912914325 : Int) * (4912914325 : Int) * (1219753569195003521494201 : Int) = (24136727164790205625 : Int) * 1104424542101 * 1104424542101 := rfl
  have hBridge6 : (q11EdgeS004G021082P05LogY * q11EdgeS004G021082P05LogY) = N3.frac (24136727164790205625) (1219753569195003521494201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P05LogY ^ 2) = (q11EdgeS004G021082P05LogY * q11EdgeS004G021082P05LogY) := pow_two q11EdgeS004G021082P05LogY
  have hBridge8 : (q11EdgeS004G021082P05LogY ^ 2) = N3.frac (24136727164790205625) (1219753569195003521494201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082P05LogH0 = N3.frac (170099838831512360887849609490724893009246907016397701057127006920078899177780434236024763192894548901866158518907840191188) (170098716835734007168045800275119240554280089878154773971507570854955210862449554283389342295097052392132141472771903873063) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G021082P05LogH1 = N3.frac (46485000666968930187640745762458457561096068075581604783530692870777750405254432072090505721596821) (139453346259108272027830832881021765639689016609997523841334723085312085888508068524283643508458463) := rfl
  have hInt19 : (1219753569195003521494201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (139453346259108272027830832881021765639689016609997523841334723085312085888508068524283643508458463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (170098716835734007168045800275119240554280089878154773971507570854955210862449554283389342295097052392132141472771903873063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (24136727164790205625 : Int) * (46485000666968930187640745762458457561096068075581604783530692870777750405254432072090505721596821 : Int) * (170098716835734007168045800275119240554280089878154773971507570854955210862449554283389342295097052392132141472771903873063 : Int) = (1121995778353719803809215605652454966817138242927085619436065123688315330879952635420897797496509734017046135936318125 : Int) * 1219753569195003521494201 * 139453346259108272027830832881021765639689016609997523841334723085312085888508068524283643508458463 := rfl
  have hBridge23 : ((q11EdgeS004G021082P05LogY ^ 2) * q11EdgeS004G021082P05LogH1) = N3.frac (1121995778353719803809215605652454966817138242927085619436065123688315330879952635420897797496509734017046135936318125) (170098716835734007168045800275119240554280089878154773971507570854955210862449554283389342295097052392132141472771903873063) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (170098716835734007168045800275119240554280089878154773971507570854955210862449554283389342295097052392132141472771903873063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (170098716835734007168045800275119240554280089878154773971507570854955210862449554283389342295097052392132141472771903873063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 170098716835734007168045800275119240554280089878154773971507570854955210862449554283389342295097052392132141472771903873063 + (1121995778353719803809215605652454966817138242927085619436065123688315330879952635420897797496509734017046135936318125 : Int) * 1) * (170098716835734007168045800275119240554280089878154773971507570854955210862449554283389342295097052392132141472771903873063 : Int) = (170099838831512360887849609490724893009246907016397701057127006920078899177780434236024763192894548901866158518907840191188 : Int) * 1 * 170098716835734007168045800275119240554280089878154773971507570854955210862449554283389342295097052392132141472771903873063 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G021082P05LogY ^ 2) * q11EdgeS004G021082P05LogH1)) = N3.frac (170099838831512360887849609490724893009246907016397701057127006920078899177780434236024763192894548901866158518907840191188) (170098716835734007168045800275119240554280089878154773971507570854955210862449554283389342295097052392132141472771903873063) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (170098716835734007168045800275119240554280089878154773971507570854955210862449554283389342295097052392132141472771903873063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (170098716835734007168045800275119240554280089878154773971507570854955210862449554283389342295097052392132141472771903873063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (170099838831512360887849609490724893009246907016397701057127006920078899177780434236024763192894548901866158518907840191188 : Int) * 170098716835734007168045800275119240554280089878154773971507570854955210862449554283389342295097052392132141472771903873063 = (170099838831512360887849609490724893009246907016397701057127006920078899177780434236024763192894548901866158518907840191188 : Int) * 170098716835734007168045800275119240554280089878154773971507570854955210862449554283389342295097052392132141472771903873063 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G021082P05LogY ^ 2) * q11EdgeS004G021082P05LogH1)) = q11EdgeS004G021082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G021082P05LogY ^ 2) 0 5 q11EdgeS004G021082P05LogH1 q11EdgeS004G021082P05LogH0 q11EdgeS004G021082P05LogH1_exact hBridge32
theorem q11EdgeS004G021082P05LogP0_exact : (q11EdgeS004G021082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G021082P05LogP0 := by
  have hBridge1 : q11EdgeS004G021082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G021082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G021082P05LogP1_exact : (q11EdgeS004G021082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G021082P05LogP1 := by
  have hBridge1 : q11EdgeS004G021082P05LogP1 = N3.frac (24136727164790205625) (1219753569195003521494201) := rfl
  have hBridge2 : q11EdgeS004G021082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G021082P05LogY = N3.frac (4912914325) (1104424542101) := rfl
  have hInt4 : (1104424542101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1104424542101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1219753569195003521494201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4912914325 : Int) * (4912914325 : Int) * (1219753569195003521494201 : Int) = (24136727164790205625 : Int) * 1104424542101 * 1104424542101 := rfl
  have hBridge8 : (q11EdgeS004G021082P05LogY * q11EdgeS004G021082P05LogY) = N3.frac (24136727164790205625) (1219753569195003521494201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082P05LogY ^ 2) = (q11EdgeS004G021082P05LogY * q11EdgeS004G021082P05LogY) := pow_two q11EdgeS004G021082P05LogY
  have hBridge10 : (q11EdgeS004G021082P05LogY ^ 2) = N3.frac (24136727164790205625) (1219753569195003521494201) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1219753569195003521494201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1219753569195003521494201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (24136727164790205625 : Int) * (1219753569195003521494201 : Int) = (24136727164790205625 : Int) * 1 * 1219753569195003521494201 := rfl
  have hBridge15 : (q11EdgeS004G021082P05LogP0 * (q11EdgeS004G021082P05LogY ^ 2)) = N3.frac (24136727164790205625) (1219753569195003521494201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1219753569195003521494201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1219753569195003521494201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24136727164790205625 : Int) * 1219753569195003521494201 = (24136727164790205625 : Int) * 1219753569195003521494201 := rfl
  have hBridge19 : (q11EdgeS004G021082P05LogP0 * (q11EdgeS004G021082P05LogY ^ 2)) = q11EdgeS004G021082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082P05LogY ^ 2) 0 q11EdgeS004G021082P05LogP0 q11EdgeS004G021082P05LogP1 q11EdgeS004G021082P05LogP0_exact hBridge19
theorem q11EdgeS004G021082P05LogP2_exact : (q11EdgeS004G021082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G021082P05LogP2 := by
  have hBridge1 : q11EdgeS004G021082P05LogP2 = N3.frac (582581598227521438044790619929781640625) (1487798769563950243658266138501877311407676628401) := rfl
  have hBridge2 : q11EdgeS004G021082P05LogP1 = N3.frac (24136727164790205625) (1219753569195003521494201) := rfl
  have hBridge3 : q11EdgeS004G021082P05LogY = N3.frac (4912914325) (1104424542101) := rfl
  have hInt4 : (1104424542101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1104424542101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1219753569195003521494201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4912914325 : Int) * (4912914325 : Int) * (1219753569195003521494201 : Int) = (24136727164790205625 : Int) * 1104424542101 * 1104424542101 := rfl
  have hBridge8 : (q11EdgeS004G021082P05LogY * q11EdgeS004G021082P05LogY) = N3.frac (24136727164790205625) (1219753569195003521494201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082P05LogY ^ 2) = (q11EdgeS004G021082P05LogY * q11EdgeS004G021082P05LogY) := pow_two q11EdgeS004G021082P05LogY
  have hBridge10 : (q11EdgeS004G021082P05LogY ^ 2) = N3.frac (24136727164790205625) (1219753569195003521494201) := hBridge9.trans hBridge8
  have hInt11 : (1219753569195003521494201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1219753569195003521494201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1487798769563950243658266138501877311407676628401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24136727164790205625 : Int) * (24136727164790205625 : Int) * (1487798769563950243658266138501877311407676628401 : Int) = (582581598227521438044790619929781640625 : Int) * 1219753569195003521494201 * 1219753569195003521494201 := rfl
  have hBridge15 : (q11EdgeS004G021082P05LogP1 * (q11EdgeS004G021082P05LogY ^ 2)) = N3.frac (582581598227521438044790619929781640625) (1487798769563950243658266138501877311407676628401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1487798769563950243658266138501877311407676628401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1487798769563950243658266138501877311407676628401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (582581598227521438044790619929781640625 : Int) * 1487798769563950243658266138501877311407676628401 = (582581598227521438044790619929781640625 : Int) * 1487798769563950243658266138501877311407676628401 := rfl
  have hBridge19 : (q11EdgeS004G021082P05LogP1 * (q11EdgeS004G021082P05LogY ^ 2)) = q11EdgeS004G021082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082P05LogY ^ 2) 1 q11EdgeS004G021082P05LogP1 q11EdgeS004G021082P05LogP2 q11EdgeS004G021082P05LogP1_exact hBridge19
theorem q11EdgeS004G021082P05LogP3_exact : (q11EdgeS004G021082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G021082P05LogP3 := by
  have hBridge1 : q11EdgeS004G021082P05LogP3 = N3.frac (14061613087645110201988918274902642847677673994943603515625) (1814747859419562882780299310688956755918736506238283191311588797353402601) := rfl
  have hBridge2 : q11EdgeS004G021082P05LogP2 = N3.frac (582581598227521438044790619929781640625) (1487798769563950243658266138501877311407676628401) := rfl
  have hBridge3 : q11EdgeS004G021082P05LogY = N3.frac (4912914325) (1104424542101) := rfl
  have hInt4 : (1104424542101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1104424542101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1219753569195003521494201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4912914325 : Int) * (4912914325 : Int) * (1219753569195003521494201 : Int) = (24136727164790205625 : Int) * 1104424542101 * 1104424542101 := rfl
  have hBridge8 : (q11EdgeS004G021082P05LogY * q11EdgeS004G021082P05LogY) = N3.frac (24136727164790205625) (1219753569195003521494201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082P05LogY ^ 2) = (q11EdgeS004G021082P05LogY * q11EdgeS004G021082P05LogY) := pow_two q11EdgeS004G021082P05LogY
  have hBridge10 : (q11EdgeS004G021082P05LogY ^ 2) = N3.frac (24136727164790205625) (1219753569195003521494201) := hBridge9.trans hBridge8
  have hInt11 : (1487798769563950243658266138501877311407676628401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1219753569195003521494201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1814747859419562882780299310688956755918736506238283191311588797353402601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (582581598227521438044790619929781640625 : Int) * (24136727164790205625 : Int) * (1814747859419562882780299310688956755918736506238283191311588797353402601 : Int) = (14061613087645110201988918274902642847677673994943603515625 : Int) * 1487798769563950243658266138501877311407676628401 * 1219753569195003521494201 := rfl
  have hBridge15 : (q11EdgeS004G021082P05LogP2 * (q11EdgeS004G021082P05LogY ^ 2)) = N3.frac (14061613087645110201988918274902642847677673994943603515625) (1814747859419562882780299310688956755918736506238283191311588797353402601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1814747859419562882780299310688956755918736506238283191311588797353402601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1814747859419562882780299310688956755918736506238283191311588797353402601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14061613087645110201988918274902642847677673994943603515625 : Int) * 1814747859419562882780299310688956755918736506238283191311588797353402601 = (14061613087645110201988918274902642847677673994943603515625 : Int) * 1814747859419562882780299310688956755918736506238283191311588797353402601 := rfl
  have hBridge19 : (q11EdgeS004G021082P05LogP2 * (q11EdgeS004G021082P05LogY ^ 2)) = q11EdgeS004G021082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082P05LogY ^ 2) 2 q11EdgeS004G021082P05LogP2 q11EdgeS004G021082P05LogP3 q11EdgeS004G021082P05LogP2_exact hBridge19
theorem q11EdgeS004G021082P05LogP4_exact : (q11EdgeS004G021082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G021082P05LogP4 := by
  have hBridge1 : q11EdgeS004G021082P05LogP4 = N3.frac (339401318593333209962550234638175168485425392935692589801352492993316650390625) (2213545178716004317902076712397170883169666930317421013354519414052572791881080452766407039816801) := rfl
  have hBridge2 : q11EdgeS004G021082P05LogP3 = N3.frac (14061613087645110201988918274902642847677673994943603515625) (1814747859419562882780299310688956755918736506238283191311588797353402601) := rfl
  have hBridge3 : q11EdgeS004G021082P05LogY = N3.frac (4912914325) (1104424542101) := rfl
  have hInt4 : (1104424542101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1104424542101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1219753569195003521494201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4912914325 : Int) * (4912914325 : Int) * (1219753569195003521494201 : Int) = (24136727164790205625 : Int) * 1104424542101 * 1104424542101 := rfl
  have hBridge8 : (q11EdgeS004G021082P05LogY * q11EdgeS004G021082P05LogY) = N3.frac (24136727164790205625) (1219753569195003521494201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082P05LogY ^ 2) = (q11EdgeS004G021082P05LogY * q11EdgeS004G021082P05LogY) := pow_two q11EdgeS004G021082P05LogY
  have hBridge10 : (q11EdgeS004G021082P05LogY ^ 2) = N3.frac (24136727164790205625) (1219753569195003521494201) := hBridge9.trans hBridge8
  have hInt11 : (1814747859419562882780299310688956755918736506238283191311588797353402601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1219753569195003521494201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2213545178716004317902076712397170883169666930317421013354519414052572791881080452766407039816801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14061613087645110201988918274902642847677673994943603515625 : Int) * (24136727164790205625 : Int) * (2213545178716004317902076712397170883169666930317421013354519414052572791881080452766407039816801 : Int) = (339401318593333209962550234638175168485425392935692589801352492993316650390625 : Int) * 1814747859419562882780299310688956755918736506238283191311588797353402601 * 1219753569195003521494201 := rfl
  have hBridge15 : (q11EdgeS004G021082P05LogP3 * (q11EdgeS004G021082P05LogY ^ 2)) = N3.frac (339401318593333209962550234638175168485425392935692589801352492993316650390625) (2213545178716004317902076712397170883169666930317421013354519414052572791881080452766407039816801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2213545178716004317902076712397170883169666930317421013354519414052572791881080452766407039816801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2213545178716004317902076712397170883169666930317421013354519414052572791881080452766407039816801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (339401318593333209962550234638175168485425392935692589801352492993316650390625 : Int) * 2213545178716004317902076712397170883169666930317421013354519414052572791881080452766407039816801 = (339401318593333209962550234638175168485425392935692589801352492993316650390625 : Int) * 2213545178716004317902076712397170883169666930317421013354519414052572791881080452766407039816801 := rfl
  have hBridge19 : (q11EdgeS004G021082P05LogP3 * (q11EdgeS004G021082P05LogY ^ 2)) = q11EdgeS004G021082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082P05LogY ^ 2) 3 q11EdgeS004G021082P05LogP3 q11EdgeS004G021082P05LogP4 q11EdgeS004G021082P05LogP3_exact hBridge19
theorem q11EdgeS004G021082P05LogP5_exact : (q11EdgeS004G021082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G021082P05LogP5 := by
  have hBridge1 : q11EdgeS004G021082P05LogP5 = N3.frac (8192037026257320789291270661117529535328599677638810913427433629302752038507981552982330322265625) (2699979632313238209016600004366972072290160156796107523357263029443733505753167528307767338017413530033843515440823871001) := rfl
  have hBridge2 : q11EdgeS004G021082P05LogP4 = N3.frac (339401318593333209962550234638175168485425392935692589801352492993316650390625) (2213545178716004317902076712397170883169666930317421013354519414052572791881080452766407039816801) := rfl
  have hBridge3 : q11EdgeS004G021082P05LogY = N3.frac (4912914325) (1104424542101) := rfl
  have hInt4 : (1104424542101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1104424542101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1219753569195003521494201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4912914325 : Int) * (4912914325 : Int) * (1219753569195003521494201 : Int) = (24136727164790205625 : Int) * 1104424542101 * 1104424542101 := rfl
  have hBridge8 : (q11EdgeS004G021082P05LogY * q11EdgeS004G021082P05LogY) = N3.frac (24136727164790205625) (1219753569195003521494201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082P05LogY ^ 2) = (q11EdgeS004G021082P05LogY * q11EdgeS004G021082P05LogY) := pow_two q11EdgeS004G021082P05LogY
  have hBridge10 : (q11EdgeS004G021082P05LogY ^ 2) = N3.frac (24136727164790205625) (1219753569195003521494201) := hBridge9.trans hBridge8
  have hInt11 : (2213545178716004317902076712397170883169666930317421013354519414052572791881080452766407039816801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1219753569195003521494201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2699979632313238209016600004366972072290160156796107523357263029443733505753167528307767338017413530033843515440823871001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (339401318593333209962550234638175168485425392935692589801352492993316650390625 : Int) * (24136727164790205625 : Int) * (2699979632313238209016600004366972072290160156796107523357263029443733505753167528307767338017413530033843515440823871001 : Int) = (8192037026257320789291270661117529535328599677638810913427433629302752038507981552982330322265625 : Int) * 2213545178716004317902076712397170883169666930317421013354519414052572791881080452766407039816801 * 1219753569195003521494201 := rfl
  have hBridge15 : (q11EdgeS004G021082P05LogP4 * (q11EdgeS004G021082P05LogY ^ 2)) = N3.frac (8192037026257320789291270661117529535328599677638810913427433629302752038507981552982330322265625) (2699979632313238209016600004366972072290160156796107523357263029443733505753167528307767338017413530033843515440823871001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2699979632313238209016600004366972072290160156796107523357263029443733505753167528307767338017413530033843515440823871001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2699979632313238209016600004366972072290160156796107523357263029443733505753167528307767338017413530033843515440823871001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8192037026257320789291270661117529535328599677638810913427433629302752038507981552982330322265625 : Int) * 2699979632313238209016600004366972072290160156796107523357263029443733505753167528307767338017413530033843515440823871001 = (8192037026257320789291270661117529535328599677638810913427433629302752038507981552982330322265625 : Int) * 2699979632313238209016600004366972072290160156796107523357263029443733505753167528307767338017413530033843515440823871001 := rfl
  have hBridge19 : (q11EdgeS004G021082P05LogP4 * (q11EdgeS004G021082P05LogY ^ 2)) = q11EdgeS004G021082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082P05LogY ^ 2) 4 q11EdgeS004G021082P05LogP4 q11EdgeS004G021082P05LogP5 q11EdgeS004G021082P05LogP4_exact hBridge19
theorem q11EdgeS004G021082P05LogP6_exact : (q11EdgeS004G021082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G021082P05LogP6 := by
  have hBridge1 : q11EdgeS004G021082P05LogP6 = N3.frac (197728962626632249687105340459399115571750650130266626443426964725300587591001171869488741132012457907199859619140625) (3293309793267885567658865295510835355333636523797061486249794928033795194142645577129971708167972485627089042631634043584099373729415392393565201) := rfl
  have hBridge2 : q11EdgeS004G021082P05LogP5 = N3.frac (8192037026257320789291270661117529535328599677638810913427433629302752038507981552982330322265625) (2699979632313238209016600004366972072290160156796107523357263029443733505753167528307767338017413530033843515440823871001) := rfl
  have hBridge3 : q11EdgeS004G021082P05LogY = N3.frac (4912914325) (1104424542101) := rfl
  have hInt4 : (1104424542101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1104424542101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1219753569195003521494201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4912914325 : Int) * (4912914325 : Int) * (1219753569195003521494201 : Int) = (24136727164790205625 : Int) * 1104424542101 * 1104424542101 := rfl
  have hBridge8 : (q11EdgeS004G021082P05LogY * q11EdgeS004G021082P05LogY) = N3.frac (24136727164790205625) (1219753569195003521494201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082P05LogY ^ 2) = (q11EdgeS004G021082P05LogY * q11EdgeS004G021082P05LogY) := pow_two q11EdgeS004G021082P05LogY
  have hBridge10 : (q11EdgeS004G021082P05LogY ^ 2) = N3.frac (24136727164790205625) (1219753569195003521494201) := hBridge9.trans hBridge8
  have hInt11 : (2699979632313238209016600004366972072290160156796107523357263029443733505753167528307767338017413530033843515440823871001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1219753569195003521494201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3293309793267885567658865295510835355333636523797061486249794928033795194142645577129971708167972485627089042631634043584099373729415392393565201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8192037026257320789291270661117529535328599677638810913427433629302752038507981552982330322265625 : Int) * (24136727164790205625 : Int) * (3293309793267885567658865295510835355333636523797061486249794928033795194142645577129971708167972485627089042631634043584099373729415392393565201 : Int) = (197728962626632249687105340459399115571750650130266626443426964725300587591001171869488741132012457907199859619140625 : Int) * 2699979632313238209016600004366972072290160156796107523357263029443733505753167528307767338017413530033843515440823871001 * 1219753569195003521494201 := rfl
  have hBridge15 : (q11EdgeS004G021082P05LogP5 * (q11EdgeS004G021082P05LogY ^ 2)) = N3.frac (197728962626632249687105340459399115571750650130266626443426964725300587591001171869488741132012457907199859619140625) (3293309793267885567658865295510835355333636523797061486249794928033795194142645577129971708167972485627089042631634043584099373729415392393565201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3293309793267885567658865295510835355333636523797061486249794928033795194142645577129971708167972485627089042631634043584099373729415392393565201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3293309793267885567658865295510835355333636523797061486249794928033795194142645577129971708167972485627089042631634043584099373729415392393565201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (197728962626632249687105340459399115571750650130266626443426964725300587591001171869488741132012457907199859619140625 : Int) * 3293309793267885567658865295510835355333636523797061486249794928033795194142645577129971708167972485627089042631634043584099373729415392393565201 = (197728962626632249687105340459399115571750650130266626443426964725300587591001171869488741132012457907199859619140625 : Int) * 3293309793267885567658865295510835355333636523797061486249794928033795194142645577129971708167972485627089042631634043584099373729415392393565201 := rfl
  have hBridge19 : (q11EdgeS004G021082P05LogP5 * (q11EdgeS004G021082P05LogY ^ 2)) = q11EdgeS004G021082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082P05LogY ^ 2) 5 q11EdgeS004G021082P05LogP5 q11EdgeS004G021082P05LogP6 q11EdgeS004G021082P05LogP5_exact hBridge19
def q11EdgeS004G021082P05LogPositive : QI := ⟨((771905568813 : Rat) / 1099511627776), ((771905568815 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G021082P05LogPositive_exact : logPos q11EdgeS004G021082P05LogArgument q11EdgeS004G021082P05LogK = q11EdgeS004G021082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G021082P05LogArgument q11EdgeS004G021082P05LogK q11EdgeS004G021082P05LogDown q11EdgeS004G021082P05LogUp q11EdgeS004G021082P05LogY q11EdgeS004G021082P05LogH0 q11EdgeS004G021082P05LogP6 q11EdgeS004G021082P05LogPositive
    q11EdgeS004G021082P05LogDown_exact q11EdgeS004G021082P05LogUp_exact q11EdgeS004G021082P05LogY_exact q11EdgeS004G021082P05LogH0_exact q11EdgeS004G021082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G021082P05LogDown = N3.frac (554668728213) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G021082P05LogUp = N3.frac (1109337456427) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G021082P05LogY = N3.frac (4912914325) (1104424542101) := rfl
  have hBridge7 : q11EdgeS004G021082P05LogH0 = N3.frac (170099838831512360887849609490724893009246907016397701057127006920078899177780434236024763192894548901866158518907840191188) (170098716835734007168045800275119240554280089878154773971507570854955210862449554283389342295097052392132141472771903873063) := rfl
  have hBridge8 : q11EdgeS004G021082P05LogP6 = N3.frac (197728962626632249687105340459399115571750650130266626443426964725300587591001171869488741132012457907199859619140625) (3293309793267885567658865295510835355333636523797061486249794928033795194142645577129971708167972485627089042631634043584099373729415392393565201) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (554668728213 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 554668728212 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G021082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1104424542101 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1104424542100 rfl
  have hInt15 : (0 : Int) * 1104424542101 ≤ (4912914325 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4912914325 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G021082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1104424542101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (170098716835734007168045800275119240554280089878154773971507570854955210862449554283389342295097052392132141472771903873063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (187861197453273190500802834727844667072335657699382211126289402162138721843624750284643817554566114505535347041150661694225592203325363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4912914325 : Int) * (170099838831512360887849609490724893009246907016397701057127006920078899177780434236024763192894548901866158518907840191188 : Int) * (187861197453273190500802834727844667072335657699382211126289402162138721843624750284643817554566114505535347041150661694225592203325363 : Int) = (835685934875528339220486064912638281499221486942803275420626915642029753900748217062886490145104367514391269420263111430098263968100 : Int) * 1104424542101 * 170098716835734007168045800275119240554280089878154773971507570854955210862449554283389342295097052392132141472771903873063 := rfl
  have hBridge21 : (q11EdgeS004G021082P05LogY * q11EdgeS004G021082P05LogH0) = N3.frac (835685934875528339220486064912638281499221486942803275420626915642029753900748217062886490145104367514391269420263111430098263968100) (187861197453273190500802834727844667072335657699382211126289402162138721843624750284643817554566114505535347041150661694225592203325363) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (187861197453273190500802834727844667072335657699382211126289402162138721843624750284643817554566114505535347041150661694225592203325363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (187861197453273190500802834727844667072335657699382211126289402162138721843624750284643817554566114505535347041150661694225592203325363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (835685934875528339220486064912638281499221486942803275420626915642029753900748217062886490145104367514391269420263111430098263968100 : Int) * (187861197453273190500802834727844667072335657699382211126289402162138721843624750284643817554566114505535347041150661694225592203325363 : Int) = (1671371869751056678440972129825276562998442973885606550841253831284059507801496434125772980290208735028782538840526222860196527936200 : Int) * 1 * 187861197453273190500802834727844667072335657699382211126289402162138721843624750284643817554566114505535347041150661694225592203325363 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G021082P05LogY * q11EdgeS004G021082P05LogH0)) = N3.frac (1671371869751056678440972129825276562998442973885606550841253831284059507801496434125772980290208735028782538840526222860196527936200) (187861197453273190500802834727844667072335657699382211126289402162138721843624750284643817554566114505535347041150661694225592203325363) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1104424542101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3293309793267885567658865295510835355333636523797061486249794928033795194142645577129971708167972485627089042631634043584099373729415392393565201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3637212160426623490490108758567794388198353145877739021800772271098876505544205738798501881556497814032264619749996896602772027715590463418684485493313027301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4912914325 : Int) * (197728962626632249687105340459399115571750650130266626443426964725300587591001171869488741132012457907199859619140625 : Int) * (3637212160426623490490108758567794388198353145877739021800772271098876505544205738798501881556497814032264619749996896602772027715590463418684485493313027301 : Int) = (971425452955771205994756594926983995784784334353050025123336137090198946706746898369398266733680720530741710960865020751953125 : Int) * 1104424542101 * 3293309793267885567658865295510835355333636523797061486249794928033795194142645577129971708167972485627089042631634043584099373729415392393565201 := rfl
  have hBridge31 : (q11EdgeS004G021082P05LogY * q11EdgeS004G021082P05LogP6) = N3.frac (971425452955771205994756594926983995784784334353050025123336137090198946706746898369398266733680720530741710960865020751953125) (3637212160426623490490108758567794388198353145877739021800772271098876505544205738798501881556497814032264619749996896602772027715590463418684485493313027301) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1104424542101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1104424542101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1219753569195003521494201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4912914325 : Int) * (4912914325 : Int) * (1219753569195003521494201 : Int) = (24136727164790205625 : Int) * 1104424542101 * 1104424542101 := rfl
  have hBridge36 : (q11EdgeS004G021082P05LogY * q11EdgeS004G021082P05LogY) = N3.frac (24136727164790205625) (1219753569195003521494201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G021082P05LogY ^ 2) = (q11EdgeS004G021082P05LogY * q11EdgeS004G021082P05LogY) := pow_two q11EdgeS004G021082P05LogY
  have hBridge38 : (q11EdgeS004G021082P05LogY ^ 2) = N3.frac (24136727164790205625) (1219753569195003521494201) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1219753569195003521494201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1219753569195003521494201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1219753569195003521494201 - (24136727164790205625 : Int) * 1) * (1219753569195003521494201 : Int) = (1219729432467838731288576 : Int) * 1 * 1219753569195003521494201 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G021082P05LogY ^ 2)) = N3.frac (1219729432467838731288576) (1219753569195003521494201) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (3637212160426623490490108758567794388198353145877739021800772271098876505544205738798501881556497814032264619749996896602772027715590463418684485493313027301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1219753569195003521494201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3637140186546182531194667163540896305628671951137704652018551439053956677838002156785002687559493082256328543855911071581711712898564729466410988915891634176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1219729432467838731288576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (971425452955771205994756594926983995784784334353050025123336137090198946706746898369398266733680720530741710960865020751953125 : Int) * 1219753569195003521494201 * (3637140186546182531194667163540896305628671951137704652018551439053956677838002156785002687559493082256328543855911071581711712898564729466410988915891634176 : Int) = (971425452955771205994756594926983995784784334353050025123336137090198946706746898369398266733680720530741710960865020751953125 : Int) * 3637212160426623490490108758567794388198353145877739021800772271098876505544205738798501881556497814032264619749996896602772027715590463418684485493313027301 * (1219729432467838731288576 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G021082P05LogY * q11EdgeS004G021082P05LogP6) / ((1 : Rat) - (q11EdgeS004G021082P05LogY ^ 2))) = N3.frac (971425452955771205994756594926983995784784334353050025123336137090198946706746898369398266733680720530741710960865020751953125) (3637140186546182531194667163540896305628671951137704652018551439053956677838002156785002687559493082256328543855911071581711712898564729466410988915891634176) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (3637140186546182531194667163540896305628671951137704652018551439053956677838002156785002687559493082256328543855911071581711712898564729466410988915891634176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1818570093273091265597333581770448152814335975568852326009275719526978338919001078392501343779746541128164271927955535790855856449282364733205494457945817088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (971425452955771205994756594926983995784784334353050025123336137090198946706746898369398266733680720530741710960865020751953125 : Int) * (1818570093273091265597333581770448152814335975568852326009275719526978338919001078392501343779746541128164271927955535790855856449282364733205494457945817088 : Int) = (971425452955771205994756594926983995784784334353050025123336137090198946706746898369398266733680720530741710960865020751953125 : Int) * 1 * 3637140186546182531194667163540896305628671951137704652018551439053956677838002156785002687559493082256328543855911071581711712898564729466410988915891634176 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G021082P05LogY * q11EdgeS004G021082P05LogP6) / ((1 : Rat) - (q11EdgeS004G021082P05LogY ^ 2)))) = N3.frac (971425452955771205994756594926983995784784334353050025123336137090198946706746898369398266733680720530741710960865020751953125) (1818570093273091265597333581770448152814335975568852326009275719526978338919001078392501343779746541128164271927955535790855856449282364733205494457945817088) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS004G021082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G021082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS004G021082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G021082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1109337456427 : Int) * 549755813888 - (554668728213 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS004G021082P05LogUp - q11EdgeS004G021082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1109337456426 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (554668728213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1109337456426 : Int) = (1 : Int) * 1099511627776 * (554668728213 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G021082P05LogUp - q11EdgeS004G021082P05LogDown) / q11EdgeS004G021082P05LogDown) = N3.frac (1) (1109337456426) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (187861197453273190500802834727844667072335657699382211126289402162138721843624750284643817554566114505535347041150661694225592203325363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (1818570093273091265597333581770448152814335975568852326009275719526978338919001078392501343779746541128164271927955535790855856449282364733205494457945817088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (38189971958734916577544005217179411209101055486945898846194790110066545117299022646242528219374677363691449710487066251607972985434929659397315383616862158848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((1671371869751056678440972129825276562998442973885606550841253831284059507801496434125772980290208735028782538840526222860196527936200 : Int) * 1818570093273091265597333581770448152814335975568852326009275719526978338919001078392501343779746541128164271927955535790855856449282364733205494457945817088 - (971425452955771205994756594926983995784784334353050025123336137090198946706746898369398266733680720530741710960865020751953125 : Int) * 187861197453273190500802834727844667072335657699382211126289402162138721843624750284643817554566114505535347041150661694225592203325363) * (38189971958734916577544005217179411209101055486945898846194790110066545117299022646242528219374677363691449710487066251607972985434929659397315383616862158848 : Int) = (339770243689027806475060505392232604336363750960039084265771443645653146478137112909279931450451631453397275073022825691284184174116855330952156265528459575 : Int) * 187861197453273190500802834727844667072335657699382211126289402162138721843624750284643817554566114505535347041150661694225592203325363 * 1818570093273091265597333581770448152814335975568852326009275719526978338919001078392501343779746541128164271927955535790855856449282364733205494457945817088 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G021082P05LogY * q11EdgeS004G021082P05LogH0)) - ((2 : Rat) * ((q11EdgeS004G021082P05LogY * q11EdgeS004G021082P05LogP6) / ((1 : Rat) - (q11EdgeS004G021082P05LogY ^ 2))))) = N3.frac (339770243689027806475060505392232604336363750960039084265771443645653146478137112909279931450451631453397275073022825691284184174116855330952156265528459575) (38189971958734916577544005217179411209101055486945898846194790110066545117299022646242528219374677363691449710487066251607972985434929659397315383616862158848) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G021082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (38189971958734916577544005217179411209101055486945898846194790110066545117299022646242528219374677363691449710487066251607972985434929659397315383616862158848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (18210397700660188950321199997510629276800658935044240401360888533623955305718909571763290509879435235830044608348401189617144100873436765383393947418624000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((339770243689027806475060505392232604336363750960039084265771443645653146478137112909279931450451631453397275073022825691284184174116855330952156265528459575 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 38189971958734916577544005217179411209101055486945898846194790110066545117299022646242528219374677363691449710487066251607972985434929659397315383616862158848) * (18210397700660188950321199997510629276800658935044240401360888533623955305718909571763290509879435235830044608348401189617144100873436765383393947418624000000000000000000000 : Int) = (12784500900530580170056970341911311012865132517930071012082171856356570028358129009759243849631497004379304791772701203309295895851957430531549804897801804374542800309554083 : Int) * 38189971958734916577544005217179411209101055486945898846194790110066545117299022646242528219374677363691449710487066251607972985434929659397315383616862158848 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G021082P05LogY * q11EdgeS004G021082P05LogH0)) - ((2 : Rat) * ((q11EdgeS004G021082P05LogY * q11EdgeS004G021082P05LogP6) / ((1 : Rat) - (q11EdgeS004G021082P05LogY ^ 2))))) + ((q11EdgeS004G021082P05LogK : Rat) * L2.lo)) = N3.frac (12784500900530580170056970341911311012865132517930071012082171856356570028358129009759243849631497004379304791772701203309295895851957430531549804897801804374542800309554083) (18210397700660188950321199997510629276800658935044240401360888533623955305718909571763290509879435235830044608348401189617144100873436765383393947418624000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (187861197453273190500802834727844667072335657699382211126289402162138721843624750284643817554566114505535347041150661694225592203325363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1818570093273091265597333581770448152814335975568852326009275719526978338919001078392501343779746541128164271927955535790855856449282364733205494457945817088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (38189971958734916577544005217179411209101055486945898846194790110066545117299022646242528219374677363691449710487066251607972985434929659397315383616862158848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((1671371869751056678440972129825276562998442973885606550841253831284059507801496434125772980290208735028782538840526222860196527936200 : Int) * 1818570093273091265597333581770448152814335975568852326009275719526978338919001078392501343779746541128164271927955535790855856449282364733205494457945817088 + (971425452955771205994756594926983995784784334353050025123336137090198946706746898369398266733680720530741710960865020751953125 : Int) * 187861197453273190500802834727844667072335657699382211126289402162138721843624750284643817554566114505535347041150661694225592203325363) * (38189971958734916577544005217179411209101055486945898846194790110066545117299022646242528219374677363691449710487066251607972985434929659397315383616862158848 : Int) = (339770243689027806475060505433032473360506141611818861252704771468614088520965213964460049208239987215080644804537552894098774436408007191308487137110490825 : Int) * 187861197453273190500802834727844667072335657699382211126289402162138721843624750284643817554566114505535347041150661694225592203325363 * 1818570093273091265597333581770448152814335975568852326009275719526978338919001078392501343779746541128164271927955535790855856449282364733205494457945817088 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G021082P05LogY * q11EdgeS004G021082P05LogH0)) + ((2 : Rat) * ((q11EdgeS004G021082P05LogY * q11EdgeS004G021082P05LogP6) / ((1 : Rat) - (q11EdgeS004G021082P05LogY ^ 2))))) = N3.frac (339770243689027806475060505433032473360506141611818861252704771468614088520965213964460049208239987215080644804537552894098774436408007191308487137110490825) (38189971958734916577544005217179411209101055486945898846194790110066545117299022646242528219374677363691449710487066251607972985434929659397315383616862158848) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (38189971958734916577544005217179411209101055486945898846194790110066545117299022646242528219374677363691449710487066251607972985434929659397315383616862158848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1109337456426 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (38189971958734916577544005217179411209101055486945898846194790110066545117299022646242528219374677363691449710487066251607972985434929659397315383616862158848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((339770243689027806475060505433032473360506141611818861252704771468614088520965213964460049208239987215080644804537552894098774436408007191308487137110490825 : Int) * 1109337456426 + (1 : Int) * 38189971958734916577544005217179411209101055486945898846194790110066545117299022646242528219374677363691449710487066251607972985434929659397315383616862158848) * (38189971958734916577544005217179411209101055486945898846194790110066545117299022646242528219374677363691449710487066251607972985434929659397315383616862158848 : Int) = (339770243723453734976359997330825584268247406919282955808587318506121515000657053953094038693838361077713270181436348692018879318987585668514461175823171273 : Int) * 38189971958734916577544005217179411209101055486945898846194790110066545117299022646242528219374677363691449710487066251607972985434929659397315383616862158848 * 1109337456426 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G021082P05LogY * q11EdgeS004G021082P05LogH0)) + ((2 : Rat) * ((q11EdgeS004G021082P05LogY * q11EdgeS004G021082P05LogP6) / ((1 : Rat) - (q11EdgeS004G021082P05LogY ^ 2))))) + ((q11EdgeS004G021082P05LogUp - q11EdgeS004G021082P05LogDown) / q11EdgeS004G021082P05LogDown)) = N3.frac (339770243723453734976359997330825584268247406919282955808587318506121515000657053953094038693838361077713270181436348692018879318987585668514461175823171273) (38189971958734916577544005217179411209101055486945898846194790110066545117299022646242528219374677363691449710487066251607972985434929659397315383616862158848) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G021082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (38189971958734916577544005217179411209101055486945898846194790110066545117299022646242528219374677363691449710487066251607972985434929659397315383616862158848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (18210397700660188950321199997510629276800658935044240401360888533623955305718909571763290509879435235830044608348401189617144100873436765383393947418624000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((339770243723453734976359997330825584268247406919282955808587318506121515000657053953094038693838361077713270181436348692018879318987585668514461175823171273 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 38189971958734916577544005217179411209101055486945898846194790110066545117299022646242528219374677363691449710487066251607972985434929659397315383616862158848) * (18210397700660188950321199997510629276800658935044240401360888533623955305718909571763290509879435235830044608348401189617144100873436765383393947418624000000000000000000000 : Int) = (12784500900546995731990244355381640248184950853070501120511087323784498126735697603334664540339984396933854258538957631247960401264706624004016406219846959593333481854628957 : Int) * 38189971958734916577544005217179411209101055486945898846194790110066545117299022646242528219374677363691449710487066251607972985434929659397315383616862158848 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G021082P05LogY * q11EdgeS004G021082P05LogH0)) + ((2 : Rat) * ((q11EdgeS004G021082P05LogY * q11EdgeS004G021082P05LogP6) / ((1 : Rat) - (q11EdgeS004G021082P05LogY ^ 2))))) + ((q11EdgeS004G021082P05LogUp - q11EdgeS004G021082P05LogDown) / q11EdgeS004G021082P05LogDown)) + ((q11EdgeS004G021082P05LogK : Rat) * L2.hi)) = N3.frac (12784500900546995731990244355381640248184950853070501120511087323784498126735697603334664540339984396933854258538957631247960401264706624004016406219846959593333481854628957) (18210397700660188950321199997510629276800658935044240401360888533623955305718909571763290509879435235830044608348401189617144100873436765383393947418624000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (18210397700660188950321199997510629276800658935044240401360888533623955305718909571763290509879435235830044608348401189617144100873436765383393947418624000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (771905568813 : Int) * 18210397700660188950321199997510629276800658935044240401360888533623955305718909571763290509879435235830044608348401189617144100873436765383393947418624000000000000000000000 ≤ (12784500900530580170056970341911311012865132517930071012082171856356570028358129009759243849631497004379304791772701203309295895851957430531549804897801804374542800309554083 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7065607523263072158684370859153672274706678301748458013899268048336703320140190550193597280171830526903003900530361559324224254147233900562907502310159944139126484037009408 rfl
  have hInt114 : (12784500900530580170056970341911311012865132517930071012082171856356570028358129009759243849631497004379304791772701203309295895851957430531549804897801804374542800309554083 : Int) * 1099511627776 < ((771905568813 : Int)+1) * 18210397700660188950321199997510629276800658935044240401360888533623955305718909571763290509879435235830044608348401189617144100873436765383393947418624000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11144790177397116791636829138356957002093980633295782387461620485287251985578719021569693229707604708927040707818039630292919846726202864820486445108464055860873515962990591 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G021082P05LogY * q11EdgeS004G021082P05LogH0)) - ((2 : Rat) * ((q11EdgeS004G021082P05LogY * q11EdgeS004G021082P05LogP6) / ((1 : Rat) - (q11EdgeS004G021082P05LogY ^ 2))))) + ((q11EdgeS004G021082P05LogK : Rat) * L2.lo))) = N3.frac (771905568813) 1099511627776 := root129_rdn_cert (771905568813 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (18210397700660188950321199997510629276800658935044240401360888533623955305718909571763290509879435235830044608348401189617144100873436765383393947418624000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((771905568815 : Int)-1) * 18210397700660188950321199997510629276800658935044240401360888533623955305718909571763290509879435235830044608348401189617144100873436765383393947418624000000000000000000000 < (12784500900546995731990244355381640248184950853070501120511087323784498126735697603334664540339984396933854258538957631247960401264706624004016406219846959593333481854628957 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6904311044714735256165419066777852620770629434141241190523510924921456981627060443309518456718982369552379284846215003632908611416703792575815762878659631984843911575109631 rfl
  have hInt118 : (12784500900546995731990244355381640248184950853070501120511087323784498126735697603334664540339984396933854258538957631247960401264706624004016406219846959593333481854628957 : Int) * 1099511627776 ≤ (771905568815 : Int) * 18210397700660188950321199997510629276800658935044240401360888533623955305718909571763290509879435235830044608348401189617144100873436765383393947418624000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11306086655945453694155780930732776656030029500902999210837377608702498324091849128453772053160452866277665323502186185984235489456732972807578184539964368015156088424890368 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G021082P05LogY * q11EdgeS004G021082P05LogH0)) + ((2 : Rat) * ((q11EdgeS004G021082P05LogY * q11EdgeS004G021082P05LogP6) / ((1 : Rat) - (q11EdgeS004G021082P05LogY ^ 2))))) + ((q11EdgeS004G021082P05LogUp - q11EdgeS004G021082P05LogDown) / q11EdgeS004G021082P05LogDown)) + ((q11EdgeS004G021082P05LogK : Rat) * L2.hi))) = N3.frac (771905568815) 1099511627776 := root129_rup_cert (771905568815 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G021082P05LogPositive.lo = N3.frac (771905568813) (1099511627776) := rfl
  have hBridge121 : q11EdgeS004G021082P05LogPositive.hi = N3.frac (771905568815) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (771905568813 : Int) * 1099511627776 = (771905568813 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G021082P05LogY * q11EdgeS004G021082P05LogH0)) - ((2 : Rat) * ((q11EdgeS004G021082P05LogY * q11EdgeS004G021082P05LogP6) / ((1 : Rat) - (q11EdgeS004G021082P05LogY ^ 2))))) + ((q11EdgeS004G021082P05LogK : Rat) * L2.lo))) = q11EdgeS004G021082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (771905568815 : Int) * 1099511627776 = (771905568815 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G021082P05LogY * q11EdgeS004G021082P05LogH0)) + ((2 : Rat) * ((q11EdgeS004G021082P05LogY * q11EdgeS004G021082P05LogP6) / ((1 : Rat) - (q11EdgeS004G021082P05LogY ^ 2))))) + ((q11EdgeS004G021082P05LogUp - q11EdgeS004G021082P05LogDown) / q11EdgeS004G021082P05LogDown)) + ((q11EdgeS004G021082P05LogK : Rat) * L2.hi))) = q11EdgeS004G021082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G021082P05LogValue : QI := ⟨((771905568813 : Rat) / 1099511627776), ((771905568815 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G021082P05LogValue_exact : logI q11EdgeS004G021082P05LogArgument = q11EdgeS004G021082P05LogValue := by
  refine q11LogI082_exact q11EdgeS004G021082P05LogArgument q11EdgeS004G021082P05LogK q11EdgeS004G021082P05LogPositive q11EdgeS004G021082P05LogValue q11EdgeS004G021082P05LogK_exact q11EdgeS004G021082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G021082P05LogArgument = N3.frac (1055341456796901381288367145577101699687849) (522996945744718403527372546568097006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (522996945744718403527372546568097006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 522996945744718403527372546568097006249999 rfl
  have hInt7 : (0 : Int) * 522996945744718403527372546568097006250000 < (1055341456796901381288367145577101699687849 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1055341456796901381288367145577101699687848 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G021082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G021082P05LogPositive.lo = N3.frac (771905568813) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G021082P05LogPositive.hi = N3.frac (771905568815) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G021082P05LogValue.lo = N3.frac (771905568813) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G021082P05LogValue.hi = N3.frac (771905568815) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (771905568813 : Int) * 1099511627776 = (771905568813 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G021082P05LogPositive.lo = q11EdgeS004G021082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (771905568815 : Int) * 1099511627776 = (771905568815 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G021082P05LogPositive.hi = q11EdgeS004G021082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G021082P05AtanMagnitude : Rat := ((856465453399284898957 : Rat) / 567281573762500000000)
def q11EdgeS004G021082P05AtanReduced : Rat := ((567281573762500000000 : Rat) / 856465453399284898957)
def q11EdgeS004G021082P05AtanRatio : Rat := ((-300270065147854696871 : Rat) / 5127706534884639595828)
def q11EdgeS004G021082P05AtanDown : Rat := ((-64385593415 : Rat) / 1099511627776)
def q11EdgeS004G021082P05AtanUp : Rat := ((-32192796707 : Rat) / 549755813888)
def q11EdgeS004G021082P05AtanIndex : Nat := 3
theorem q11EdgeS004G021082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G021082P05AtanArgument = q11EdgeS004G021082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS004G021082P05AtanArgument = N3.frac (856465453399284898957) (567281573762500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (567281573762500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 567281573762499999999 rfl
  have hInt5 : (0 : Int) * 567281573762500000000 ≤ (856465453399284898957 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 856465453399284898957 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G021082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G021082P05AtanMagnitude = N3.frac (856465453399284898957) (567281573762500000000) := rfl
  have hInt8 : (567281573762500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (567281573762500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (856465453399284898957 : Int) * 567281573762500000000 = (856465453399284898957 : Int) * 567281573762500000000 := rfl
  have hBridge11 : q11EdgeS004G021082P05AtanArgument = q11EdgeS004G021082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G021082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS004G021082P05AtanMagnitude = q11EdgeS004G021082P05AtanReduced := by
  have hBridge1 : q11EdgeS004G021082P05AtanMagnitude = N3.frac (856465453399284898957) (567281573762500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (567281573762500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 567281573762499999999 rfl
  have hInt5 : (1 : Int) * 567281573762500000000 < (856465453399284898957 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 289183879636784898956 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G021082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (567281573762500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (856465453399284898957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (856465453399284898957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 567281573762500000000 * (856465453399284898957 : Int) = (567281573762500000000 : Int) * 1 * (856465453399284898957 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G021082P05AtanMagnitude) = N3.frac (567281573762500000000) (856465453399284898957) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G021082P05AtanReduced = N3.frac (567281573762500000000) (856465453399284898957) := rfl
  have hInt14 : (856465453399284898957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (856465453399284898957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (567281573762500000000 : Int) * 856465453399284898957 = (567281573762500000000 : Int) * 856465453399284898957 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G021082P05AtanMagnitude) = q11EdgeS004G021082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G021082P05AtanIndex_exact : atIdx q11EdgeS004G021082P05AtanReduced = q11EdgeS004G021082P05AtanIndex := by
  have hBridge1 : q11EdgeS004G021082P05AtanReduced = N3.frac (567281573762500000000) (856465453399284898957) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (856465453399284898957 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 856465453399284898956 rfl
  have hInt12 : (1 : Int) * 856465453399284898957 ≤ (567281573762500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3681787136700715101043 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G021082P05AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (856465453399284898957 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 856465453399284898956 rfl
  have hInt24 : (3 : Int) * 856465453399284898957 ≤ (567281573762500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1968856229902145303129 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G021082P05AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (856465453399284898957 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 856465453399284898956 rfl
  have hInt36 : (5 : Int) * 856465453399284898957 ≤ (567281573762500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 255925323103575505215 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G021082P05AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G021082P05AtanIndex]
theorem q11EdgeS004G021082P05AtanRatio_exact : (q11EdgeS004G021082P05AtanReduced - (q11EdgeS004G021082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS004G021082P05AtanReduced * ((q11EdgeS004G021082P05AtanIndex : Rat) / 4)) = q11EdgeS004G021082P05AtanRatio := by
  have hBridge1 : q11EdgeS004G021082P05AtanReduced = N3.frac (567281573762500000000) (856465453399284898957) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G021082P05AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G021082P05AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G021082P05AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G021082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (856465453399284898957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3425861813597139595828 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((567281573762500000000 : Int) * 4 - (3 : Int) * 856465453399284898957) * (3425861813597139595828 : Int) = (-300270065147854696871 : Int) * 856465453399284898957 * 4 := rfl
  have hBridge16 : (q11EdgeS004G021082P05AtanReduced - ((q11EdgeS004G021082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (-300270065147854696871) (3425861813597139595828) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (856465453399284898957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (856465453399284898957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (567281573762500000000 : Int) * (3 : Int) * (856465453399284898957 : Int) = (425461180321875000000 : Int) * 856465453399284898957 * 4 := rfl
  have hBridge22 : (q11EdgeS004G021082P05AtanReduced * ((q11EdgeS004G021082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (425461180321875000000) (856465453399284898957) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (856465453399284898957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (856465453399284898957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 856465453399284898957 + (425461180321875000000 : Int) * 1) * (856465453399284898957 : Int) = (1281926633721159898957 : Int) * 1 * 856465453399284898957 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G021082P05AtanReduced * ((q11EdgeS004G021082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1281926633721159898957) (856465453399284898957) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3425861813597139595828 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (856465453399284898957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5127706534884639595828 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1281926633721159898957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-300270065147854696871 : Int) * 856465453399284898957 * (5127706534884639595828 : Int) = (-300270065147854696871 : Int) * 3425861813597139595828 * (1281926633721159898957 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G021082P05AtanReduced - ((q11EdgeS004G021082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G021082P05AtanReduced * ((q11EdgeS004G021082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-300270065147854696871) (5127706534884639595828) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G021082P05AtanRatio = N3.frac (-300270065147854696871) (5127706534884639595828) := rfl
  have hInt35 : (5127706534884639595828 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (5127706534884639595828 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-300270065147854696871 : Int) * 5127706534884639595828 = (-300270065147854696871 : Int) * 5127706534884639595828 := rfl
  have hBridge38 : ((q11EdgeS004G021082P05AtanReduced - ((q11EdgeS004G021082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G021082P05AtanReduced * ((q11EdgeS004G021082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G021082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G021082P05AtanDown_exact : rdn q11EdgeS004G021082P05AtanRatio = q11EdgeS004G021082P05AtanDown := by
  have hBridge1 : q11EdgeS004G021082P05AtanRatio = N3.frac (-300270065147854696871) (5127706534884639595828) := rfl
  have hInt2 : 0 < (5127706534884639595828 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-64385593415 : Int) * 5127706534884639595828 ≤ (-300270065147854696871 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3397635074831274383724 rfl
  have hInt4 : (-300270065147854696871 : Int) * 1099511627776 < ((-64385593415 : Int)+1) * 5127706534884639595828 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1730071460053365212103 rfl
  have hBridge5 : (rdn q11EdgeS004G021082P05AtanRatio) = N3.frac (-64385593415) 1099511627776 := root129_rdn_cert (-64385593415 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G021082P05AtanDown = N3.frac (-64385593415) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-64385593415 : Int) * 1099511627776 = (-64385593415 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G021082P05AtanRatio) = q11EdgeS004G021082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G021082P05AtanUp_exact : rup q11EdgeS004G021082P05AtanRatio = q11EdgeS004G021082P05AtanUp := by
  have hBridge1 : q11EdgeS004G021082P05AtanRatio = N3.frac (-300270065147854696871) (5127706534884639595828) := rfl
  have hInt2 : 0 < (5127706534884639595828 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-64385593414 : Int)-1) * 5127706534884639595828 < (-300270065147854696871 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3397635074831274383723 rfl
  have hInt4 : (-300270065147854696871 : Int) * 1099511627776 ≤ (-64385593414 : Int) * 5127706534884639595828 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1730071460053365212104 rfl
  have hBridge5 : (rup q11EdgeS004G021082P05AtanRatio) = N3.frac (-64385593414) 1099511627776 := root129_rup_cert (-64385593414 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G021082P05AtanUp = N3.frac (-32192796707) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-64385593414 : Int) * 549755813888 = (-32192796707 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G021082P05AtanRatio) = q11EdgeS004G021082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G021082P05AtanH0 : Rat := ((162496174339192063168226227039108225079634046690886115048517905968105376511224481441549178040091824578976732002442928486963 : Rat) / (63 * 2 ^ 400))
def q11EdgeS004G021082P05AtanH1 : Rat := ((44763664842975659395401912547821512396747679428699093009098848465907309548318819641641771284580061 : Rat) / (63 * 2 ^ 320))
def q11EdgeS004G021082P05AtanH2 : Rat := ((111039450406621071054882845712812538843576369252963916654076577550532583263 : Rat) / (315 * 2 ^ 240))
def q11EdgeS004G021082P05AtanH3 : Rat := ((13118531907197979334063141352764581749360458483709 : Rat) / (63 * 2 ^ 160))
def q11EdgeS004G021082P05AtanH4 : Rat := ((1205534043091482336318901 : Rat) / (9 * 2 ^ 80))
def q11EdgeS004G021082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G021082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G021082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G021082P05AtanP1 : Rat := ((4145504639401691362225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G021082P05AtanP2 : Rat := ((17185208715300947132261289674036176156950625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G021082P05AtanP3 : Rat := ((71241362458366456516853102558230510806258925845864936958315140625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G021082P05AtanP4 : Rat := ((295331398588455629785272515103188301615519253600513826107228711995024216253498687890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G021082P05AtanP5 : Rat := ((1224297683009432936927324969326881068872317855511369616090661571778327303637131485479729935970410268056640625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G021082P05AtanP6 : Rat := ((5075331724924345524848590420164237851165643366570799864721039375449020442757186056039092133526299258567103353561158751113525390625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G021082P05AtanH6_exact : hsum (-q11EdgeS004G021082P05AtanDown ^ 2) 6 0 = q11EdgeS004G021082P05AtanH6 := by
  have hBridge1 : q11EdgeS004G021082P05AtanDown = N3.frac (-64385593415) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-64385593415 : Int) * (-64385593415 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4145504639401691362225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G021082P05AtanDown * q11EdgeS004G021082P05AtanDown) = N3.frac (4145504639401691362225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P05AtanDown ^ 2) = (q11EdgeS004G021082P05AtanDown * q11EdgeS004G021082P05AtanDown) := pow_two q11EdgeS004G021082P05AtanDown
  have hBridge8 : (q11EdgeS004G021082P05AtanDown ^ 2) = N3.frac (4145504639401691362225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G021082P05AtanDown ^ 2)) = N3.frac (-4145504639401691362225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4145504639401691362225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G021082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G021082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G021082P05AtanH5_exact : hsum (-q11EdgeS004G021082P05AtanDown ^ 2) 5 1 = q11EdgeS004G021082P05AtanH5 := by
  have hBridge1 : q11EdgeS004G021082P05AtanDown = N3.frac (-64385593415) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-64385593415 : Int) * (-64385593415 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4145504639401691362225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G021082P05AtanDown * q11EdgeS004G021082P05AtanDown) = N3.frac (4145504639401691362225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P05AtanDown ^ 2) = (q11EdgeS004G021082P05AtanDown * q11EdgeS004G021082P05AtanDown) := pow_two q11EdgeS004G021082P05AtanDown
  have hBridge8 : (q11EdgeS004G021082P05AtanDown ^ 2) = N3.frac (4145504639401691362225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G021082P05AtanDown ^ 2)) = N3.frac (-4145504639401691362225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4145504639401691362225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G021082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G021082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4145504639401691362225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G021082P05AtanDown ^ 2)) * q11EdgeS004G021082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G021082P05AtanDown ^ 2)) * q11EdgeS004G021082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G021082P05AtanDown ^ 2)) * q11EdgeS004G021082P05AtanH6)) = q11EdgeS004G021082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G021082P05AtanDown ^ 2) 5 0 q11EdgeS004G021082P05AtanH6 q11EdgeS004G021082P05AtanH5 q11EdgeS004G021082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_1b846f806458bdd6 : q11EdgeS004G021082P05AtanH4 = N3.frac (1205534043091482336318901) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G021082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082P05AtanH4_exact : hsum (-q11EdgeS004G021082P05AtanDown ^ 2) 4 2 = q11EdgeS004G021082P05AtanH4 := by
  have hBridge1 : q11EdgeS004G021082P05AtanDown = N3.frac (-64385593415) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-64385593415 : Int) * (-64385593415 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4145504639401691362225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G021082P05AtanDown * q11EdgeS004G021082P05AtanDown) = N3.frac (4145504639401691362225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P05AtanDown ^ 2) = (q11EdgeS004G021082P05AtanDown * q11EdgeS004G021082P05AtanDown) := pow_two q11EdgeS004G021082P05AtanDown
  have hBridge8 : (q11EdgeS004G021082P05AtanDown ^ 2) = N3.frac (4145504639401691362225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G021082P05AtanDown ^ 2)) = N3.frac (-4145504639401691362225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4145504639401691362225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G021082P05AtanH4 = N3.frac (1205534043091482336318901) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1b846f806458bdd6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G021082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-4145504639401691362225 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-376864058127426487475 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G021082P05AtanDown ^ 2)) * q11EdgeS004G021082P05AtanH5) = N3.frac (-376864058127426487475) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-376864058127426487475 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1205534043091482336318901 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G021082P05AtanDown ^ 2)) * q11EdgeS004G021082P05AtanH5)) = N3.frac (1205534043091482336318901) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1205534043091482336318901 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1205534043091482336318901 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G021082P05AtanDown ^ 2)) * q11EdgeS004G021082P05AtanH5)) = q11EdgeS004G021082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G021082P05AtanDown ^ 2) 4 1 q11EdgeS004G021082P05AtanH5 q11EdgeS004G021082P05AtanH4 q11EdgeS004G021082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1a3285b161009516 : q11EdgeS004G021082P05AtanH3 = N3.frac (13118531907197979334063141352764581749360458483709) (((63 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G021082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082P05AtanH3_exact : hsum (-q11EdgeS004G021082P05AtanDown ^ 2) 3 3 = q11EdgeS004G021082P05AtanH3 := by
  have hBridge1 : q11EdgeS004G021082P05AtanDown = N3.frac (-64385593415) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-64385593415 : Int) * (-64385593415 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4145504639401691362225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G021082P05AtanDown * q11EdgeS004G021082P05AtanDown) = N3.frac (4145504639401691362225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P05AtanDown ^ 2) = (q11EdgeS004G021082P05AtanDown * q11EdgeS004G021082P05AtanDown) := pow_two q11EdgeS004G021082P05AtanDown
  have hBridge8 : (q11EdgeS004G021082P05AtanDown ^ 2) = N3.frac (4145504639401691362225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G021082P05AtanDown ^ 2)) = N3.frac (-4145504639401691362225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4145504639401691362225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G021082P05AtanH3 = N3.frac (13118531907197979334063141352764581749360458483709) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1a3285b161009516
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G021082P05AtanH4 = N3.frac (1205534043091482336318901) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1b846f806458bdd6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-4145504639401691362225 : Int) * (1205534043091482336318901 : Int) * (((9 * 2 ^ 160 : Nat) : Int) : Int) = (-4997546968592418538574591668852203934704914725 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G021082P05AtanDown ^ 2)) * q11EdgeS004G021082P05AtanH4) = N3.frac (-4997546968592418538574591668852203934704914725) (((9 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 160 : Nat) : Int) + (-4997546968592418538574591668852203934704914725 : Int) * 7) * (((63 * 2 ^ 160 : Nat) : Int) : Int) = (13118531907197979334063141352764581749360458483709 : Int) * 7 * ((9 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G021082P05AtanDown ^ 2)) * q11EdgeS004G021082P05AtanH4)) = N3.frac (13118531907197979334063141352764581749360458483709) (((63 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (13118531907197979334063141352764581749360458483709 : Int) * ((63 * 2 ^ 160 : Nat) : Int) = (13118531907197979334063141352764581749360458483709 : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G021082P05AtanDown ^ 2)) * q11EdgeS004G021082P05AtanH4)) = q11EdgeS004G021082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G021082P05AtanDown ^ 2) 3 2 q11EdgeS004G021082P05AtanH4 q11EdgeS004G021082P05AtanH3 q11EdgeS004G021082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_62cb8dc93ee15589 : q11EdgeS004G021082P05AtanH2 = N3.frac (111039450406621071054882845712812538843576369252963916654076577550532583263) (((315 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G021082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082P05AtanH2_exact : hsum (-q11EdgeS004G021082P05AtanDown ^ 2) 2 4 = q11EdgeS004G021082P05AtanH2 := by
  have hBridge1 : q11EdgeS004G021082P05AtanDown = N3.frac (-64385593415) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-64385593415 : Int) * (-64385593415 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4145504639401691362225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G021082P05AtanDown * q11EdgeS004G021082P05AtanDown) = N3.frac (4145504639401691362225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P05AtanDown ^ 2) = (q11EdgeS004G021082P05AtanDown * q11EdgeS004G021082P05AtanDown) := pow_two q11EdgeS004G021082P05AtanDown
  have hBridge8 : (q11EdgeS004G021082P05AtanDown ^ 2) = N3.frac (4145504639401691362225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G021082P05AtanDown ^ 2)) = N3.frac (-4145504639401691362225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4145504639401691362225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G021082P05AtanH2 = N3.frac (111039450406621071054882845712812538843576369252963916654076577550532583263) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_62cb8dc93ee15589
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G021082P05AtanH3 = N3.frac (13118531907197979334063141352764581749360458483709) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1a3285b161009516
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-4145504639401691362225 : Int) * (13118531907197979334063141352764581749360458483709 : Int) * (((63 * 2 ^ 240 : Nat) : Int) : Int) = (-54382934883428341772979366798265530711023250040015541516922626180492525 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G021082P05AtanDown ^ 2)) * q11EdgeS004G021082P05AtanH3) = N3.frac (-54382934883428341772979366798265530711023250040015541516922626180492525) (((63 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 240 : Nat) : Int) + (-54382934883428341772979366798265530711023250040015541516922626180492525 : Int) * 5) * (((315 * 2 ^ 240 : Nat) : Int) : Int) = (111039450406621071054882845712812538843576369252963916654076577550532583263 : Int) * 5 * ((63 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G021082P05AtanDown ^ 2)) * q11EdgeS004G021082P05AtanH3)) = N3.frac (111039450406621071054882845712812538843576369252963916654076577550532583263) (((315 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (111039450406621071054882845712812538843576369252963916654076577550532583263 : Int) * ((315 * 2 ^ 240 : Nat) : Int) = (111039450406621071054882845712812538843576369252963916654076577550532583263 : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G021082P05AtanDown ^ 2)) * q11EdgeS004G021082P05AtanH3)) = q11EdgeS004G021082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G021082P05AtanDown ^ 2) 2 3 q11EdgeS004G021082P05AtanH3 q11EdgeS004G021082P05AtanH2 q11EdgeS004G021082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ba0f4e1cd234f2c8 : q11EdgeS004G021082P05AtanH1 = N3.frac (44763664842975659395401912547821512396747679428699093009098848465907309548318819641641771284580061) (((63 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G021082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082P05AtanH1_exact : hsum (-q11EdgeS004G021082P05AtanDown ^ 2) 1 5 = q11EdgeS004G021082P05AtanH1 := by
  have hBridge1 : q11EdgeS004G021082P05AtanDown = N3.frac (-64385593415) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-64385593415 : Int) * (-64385593415 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4145504639401691362225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G021082P05AtanDown * q11EdgeS004G021082P05AtanDown) = N3.frac (4145504639401691362225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P05AtanDown ^ 2) = (q11EdgeS004G021082P05AtanDown * q11EdgeS004G021082P05AtanDown) := pow_two q11EdgeS004G021082P05AtanDown
  have hBridge8 : (q11EdgeS004G021082P05AtanDown ^ 2) = N3.frac (4145504639401691362225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G021082P05AtanDown ^ 2)) = N3.frac (-4145504639401691362225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4145504639401691362225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G021082P05AtanH1 = N3.frac (44763664842975659395401912547821512396747679428699093009098848465907309548318819641641771284580061) (((63 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ba0f4e1cd234f2c8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G021082P05AtanH2 = N3.frac (111039450406621071054882845712812538843576369252963916654076577550532583263) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_62cb8dc93ee15589
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-4145504639401691362225 : Int) * (111039450406621071054882845712812538843576369252963916654076577550532583263 : Int) * (((63 * 2 ^ 320 : Nat) : Int) : Int) = (-92062911363452334893543281739082009909115540790615159789025298359304693074631908840432541088035 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G021082P05AtanDown ^ 2)) * q11EdgeS004G021082P05AtanH2) = N3.frac (-92062911363452334893543281739082009909115540790615159789025298359304693074631908840432541088035) (((63 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 320 : Nat) : Int) + (-92062911363452334893543281739082009909115540790615159789025298359304693074631908840432541088035 : Int) * 3) * (((63 * 2 ^ 320 : Nat) : Int) : Int) = (44763664842975659395401912547821512396747679428699093009098848465907309548318819641641771284580061 : Int) * 3 * ((63 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G021082P05AtanDown ^ 2)) * q11EdgeS004G021082P05AtanH2)) = N3.frac (44763664842975659395401912547821512396747679428699093009098848465907309548318819641641771284580061) (((63 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (44763664842975659395401912547821512396747679428699093009098848465907309548318819641641771284580061 : Int) * ((63 * 2 ^ 320 : Nat) : Int) = (44763664842975659395401912547821512396747679428699093009098848465907309548318819641641771284580061 : Int) * ((63 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G021082P05AtanDown ^ 2)) * q11EdgeS004G021082P05AtanH2)) = q11EdgeS004G021082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G021082P05AtanDown ^ 2) 1 4 q11EdgeS004G021082P05AtanH2 q11EdgeS004G021082P05AtanH1 q11EdgeS004G021082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_77c4acc08bff5620 : q11EdgeS004G021082P05AtanH0 = N3.frac (162496174339192063168226227039108225079634046690886115048517905968105376511224481441549178040091824578976732002442928486963) (((63 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G021082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082P05AtanH0_exact : hsum (-q11EdgeS004G021082P05AtanDown ^ 2) 0 6 = q11EdgeS004G021082P05AtanH0 := by
  have hBridge1 : q11EdgeS004G021082P05AtanDown = N3.frac (-64385593415) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-64385593415 : Int) * (-64385593415 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4145504639401691362225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G021082P05AtanDown * q11EdgeS004G021082P05AtanDown) = N3.frac (4145504639401691362225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P05AtanDown ^ 2) = (q11EdgeS004G021082P05AtanDown * q11EdgeS004G021082P05AtanDown) := pow_two q11EdgeS004G021082P05AtanDown
  have hBridge8 : (q11EdgeS004G021082P05AtanDown ^ 2) = N3.frac (4145504639401691362225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G021082P05AtanDown ^ 2)) = N3.frac (-4145504639401691362225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4145504639401691362225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G021082P05AtanH0 = N3.frac (162496174339192063168226227039108225079634046690886115048517905968105376511224481441549178040091824578976732002442928486963) (((63 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_77c4acc08bff5620
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G021082P05AtanH1 = N3.frac (44763664842975659395401912547821512396747679428699093009098848465907309548318819641641771284580061) (((63 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ba0f4e1cd234f2c8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-4145504639401691362225 : Int) * (44763664842975659395401912547821512396747679428699093009098848465907309548318819641641771284580061 : Int) * (((63 * 2 ^ 400 : Nat) : Int) : Int) = (-185567980283177980096680797081523003137418257354966259813633493955423675836513820118479216556858801485167831840163595725 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G021082P05AtanDown ^ 2)) * q11EdgeS004G021082P05AtanH1) = N3.frac (-185567980283177980096680797081523003137418257354966259813633493955423675836513820118479216556858801485167831840163595725) (((63 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 400 : Nat) : Int) + (-185567980283177980096680797081523003137418257354966259813633493955423675836513820118479216556858801485167831840163595725 : Int) * 1) * (((63 * 2 ^ 400 : Nat) : Int) : Int) = (162496174339192063168226227039108225079634046690886115048517905968105376511224481441549178040091824578976732002442928486963 : Int) * 1 * ((63 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G021082P05AtanDown ^ 2)) * q11EdgeS004G021082P05AtanH1)) = N3.frac (162496174339192063168226227039108225079634046690886115048517905968105376511224481441549178040091824578976732002442928486963) (((63 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (162496174339192063168226227039108225079634046690886115048517905968105376511224481441549178040091824578976732002442928486963 : Int) * ((63 * 2 ^ 400 : Nat) : Int) = (162496174339192063168226227039108225079634046690886115048517905968105376511224481441549178040091824578976732002442928486963 : Int) * ((63 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G021082P05AtanDown ^ 2)) * q11EdgeS004G021082P05AtanH1)) = q11EdgeS004G021082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G021082P05AtanDown ^ 2) 0 5 q11EdgeS004G021082P05AtanH1 q11EdgeS004G021082P05AtanH0 q11EdgeS004G021082P05AtanH1_exact hBridge33
theorem q11EdgeS004G021082P05AtanP0_exact : (q11EdgeS004G021082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G021082P05AtanP0 := by
  have hBridge1 : q11EdgeS004G021082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G021082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_dadcec88ef0a9fcc : q11EdgeS004G021082P05AtanP1 = N3.frac (4145504639401691362225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G021082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082P05AtanP1_exact : (q11EdgeS004G021082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G021082P05AtanP1 := by
  have hBridge1 : q11EdgeS004G021082P05AtanP1 = N3.frac (4145504639401691362225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_dadcec88ef0a9fcc
  have hBridge2 : q11EdgeS004G021082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G021082P05AtanDown = N3.frac (-64385593415) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-64385593415 : Int) * (-64385593415 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4145504639401691362225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G021082P05AtanDown * q11EdgeS004G021082P05AtanDown) = N3.frac (4145504639401691362225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082P05AtanDown ^ 2) = (q11EdgeS004G021082P05AtanDown * q11EdgeS004G021082P05AtanDown) := pow_two q11EdgeS004G021082P05AtanDown
  have hBridge10 : (q11EdgeS004G021082P05AtanDown ^ 2) = N3.frac (4145504639401691362225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4145504639401691362225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4145504639401691362225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G021082P05AtanP0 * (q11EdgeS004G021082P05AtanDown ^ 2)) = N3.frac (4145504639401691362225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4145504639401691362225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (4145504639401691362225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G021082P05AtanP0 * (q11EdgeS004G021082P05AtanDown ^ 2)) = q11EdgeS004G021082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082P05AtanDown ^ 2) 0 q11EdgeS004G021082P05AtanP0 q11EdgeS004G021082P05AtanP1 q11EdgeS004G021082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_5693c08637522bed : q11EdgeS004G021082P05AtanP2 = N3.frac (17185208715300947132261289674036176156950625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G021082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082P05AtanP2_exact : (q11EdgeS004G021082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G021082P05AtanP2 := by
  have hBridge1 : q11EdgeS004G021082P05AtanP2 = N3.frac (17185208715300947132261289674036176156950625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5693c08637522bed
  have hBridge2 : q11EdgeS004G021082P05AtanP1 = N3.frac (4145504639401691362225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_dadcec88ef0a9fcc
  have hBridge3 : q11EdgeS004G021082P05AtanDown = N3.frac (-64385593415) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-64385593415 : Int) * (-64385593415 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4145504639401691362225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G021082P05AtanDown * q11EdgeS004G021082P05AtanDown) = N3.frac (4145504639401691362225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082P05AtanDown ^ 2) = (q11EdgeS004G021082P05AtanDown * q11EdgeS004G021082P05AtanDown) := pow_two q11EdgeS004G021082P05AtanDown
  have hBridge10 : (q11EdgeS004G021082P05AtanDown ^ 2) = N3.frac (4145504639401691362225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4145504639401691362225 : Int) * (4145504639401691362225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (17185208715300947132261289674036176156950625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G021082P05AtanP1 * (q11EdgeS004G021082P05AtanDown ^ 2)) = N3.frac (17185208715300947132261289674036176156950625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17185208715300947132261289674036176156950625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (17185208715300947132261289674036176156950625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G021082P05AtanP1 * (q11EdgeS004G021082P05AtanDown ^ 2)) = q11EdgeS004G021082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082P05AtanDown ^ 2) 1 q11EdgeS004G021082P05AtanP1 q11EdgeS004G021082P05AtanP2 q11EdgeS004G021082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_cc6fb74531b8723d : q11EdgeS004G021082P05AtanP3 = N3.frac (71241362458366456516853102558230510806258925845864936958315140625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G021082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082P05AtanP3_exact : (q11EdgeS004G021082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G021082P05AtanP3 := by
  have hBridge1 : q11EdgeS004G021082P05AtanP3 = N3.frac (71241362458366456516853102558230510806258925845864936958315140625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cc6fb74531b8723d
  have hBridge2 : q11EdgeS004G021082P05AtanP2 = N3.frac (17185208715300947132261289674036176156950625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5693c08637522bed
  have hBridge3 : q11EdgeS004G021082P05AtanDown = N3.frac (-64385593415) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-64385593415 : Int) * (-64385593415 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4145504639401691362225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G021082P05AtanDown * q11EdgeS004G021082P05AtanDown) = N3.frac (4145504639401691362225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082P05AtanDown ^ 2) = (q11EdgeS004G021082P05AtanDown * q11EdgeS004G021082P05AtanDown) := pow_two q11EdgeS004G021082P05AtanDown
  have hBridge10 : (q11EdgeS004G021082P05AtanDown ^ 2) = N3.frac (4145504639401691362225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17185208715300947132261289674036176156950625 : Int) * (4145504639401691362225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (71241362458366456516853102558230510806258925845864936958315140625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G021082P05AtanP2 * (q11EdgeS004G021082P05AtanDown ^ 2)) = N3.frac (71241362458366456516853102558230510806258925845864936958315140625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (71241362458366456516853102558230510806258925845864936958315140625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (71241362458366456516853102558230510806258925845864936958315140625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G021082P05AtanP2 * (q11EdgeS004G021082P05AtanDown ^ 2)) = q11EdgeS004G021082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082P05AtanDown ^ 2) 2 q11EdgeS004G021082P05AtanP2 q11EdgeS004G021082P05AtanP3 q11EdgeS004G021082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_04a83d9702f1025d : q11EdgeS004G021082P05AtanP4 = N3.frac (295331398588455629785272515103188301615519253600513826107228711995024216253498687890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G021082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082P05AtanP4_exact : (q11EdgeS004G021082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G021082P05AtanP4 := by
  have hBridge1 : q11EdgeS004G021082P05AtanP4 = N3.frac (295331398588455629785272515103188301615519253600513826107228711995024216253498687890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_04a83d9702f1025d
  have hBridge2 : q11EdgeS004G021082P05AtanP3 = N3.frac (71241362458366456516853102558230510806258925845864936958315140625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cc6fb74531b8723d
  have hBridge3 : q11EdgeS004G021082P05AtanDown = N3.frac (-64385593415) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-64385593415 : Int) * (-64385593415 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4145504639401691362225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G021082P05AtanDown * q11EdgeS004G021082P05AtanDown) = N3.frac (4145504639401691362225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082P05AtanDown ^ 2) = (q11EdgeS004G021082P05AtanDown * q11EdgeS004G021082P05AtanDown) := pow_two q11EdgeS004G021082P05AtanDown
  have hBridge10 : (q11EdgeS004G021082P05AtanDown ^ 2) = N3.frac (4145504639401691362225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (71241362458366456516853102558230510806258925845864936958315140625 : Int) * (4145504639401691362225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (295331398588455629785272515103188301615519253600513826107228711995024216253498687890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G021082P05AtanP3 * (q11EdgeS004G021082P05AtanDown ^ 2)) = N3.frac (295331398588455629785272515103188301615519253600513826107228711995024216253498687890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (295331398588455629785272515103188301615519253600513826107228711995024216253498687890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (295331398588455629785272515103188301615519253600513826107228711995024216253498687890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G021082P05AtanP3 * (q11EdgeS004G021082P05AtanDown ^ 2)) = q11EdgeS004G021082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082P05AtanDown ^ 2) 3 q11EdgeS004G021082P05AtanP3 q11EdgeS004G021082P05AtanP4 q11EdgeS004G021082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_99eb5eb7ad009bc5 : q11EdgeS004G021082P05AtanP5 = N3.frac (1224297683009432936927324969326881068872317855511369616090661571778327303637131485479729935970410268056640625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G021082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082P05AtanP5_exact : (q11EdgeS004G021082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G021082P05AtanP5 := by
  have hBridge1 : q11EdgeS004G021082P05AtanP5 = N3.frac (1224297683009432936927324969326881068872317855511369616090661571778327303637131485479729935970410268056640625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_99eb5eb7ad009bc5
  have hBridge2 : q11EdgeS004G021082P05AtanP4 = N3.frac (295331398588455629785272515103188301615519253600513826107228711995024216253498687890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_04a83d9702f1025d
  have hBridge3 : q11EdgeS004G021082P05AtanDown = N3.frac (-64385593415) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-64385593415 : Int) * (-64385593415 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4145504639401691362225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G021082P05AtanDown * q11EdgeS004G021082P05AtanDown) = N3.frac (4145504639401691362225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082P05AtanDown ^ 2) = (q11EdgeS004G021082P05AtanDown * q11EdgeS004G021082P05AtanDown) := pow_two q11EdgeS004G021082P05AtanDown
  have hBridge10 : (q11EdgeS004G021082P05AtanDown ^ 2) = N3.frac (4145504639401691362225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (295331398588455629785272515103188301615519253600513826107228711995024216253498687890625 : Int) * (4145504639401691362225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1224297683009432936927324969326881068872317855511369616090661571778327303637131485479729935970410268056640625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G021082P05AtanP4 * (q11EdgeS004G021082P05AtanDown ^ 2)) = N3.frac (1224297683009432936927324969326881068872317855511369616090661571778327303637131485479729935970410268056640625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1224297683009432936927324969326881068872317855511369616090661571778327303637131485479729935970410268056640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1224297683009432936927324969326881068872317855511369616090661571778327303637131485479729935970410268056640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G021082P05AtanP4 * (q11EdgeS004G021082P05AtanDown ^ 2)) = q11EdgeS004G021082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082P05AtanDown ^ 2) 4 q11EdgeS004G021082P05AtanP4 q11EdgeS004G021082P05AtanP5 q11EdgeS004G021082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_22fbcb41f9936e7d : q11EdgeS004G021082P05AtanP6 = N3.frac (5075331724924345524848590420164237851165643366570799864721039375449020442757186056039092133526299258567103353561158751113525390625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G021082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082P05AtanP6_exact : (q11EdgeS004G021082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G021082P05AtanP6 := by
  have hBridge1 : q11EdgeS004G021082P05AtanP6 = N3.frac (5075331724924345524848590420164237851165643366570799864721039375449020442757186056039092133526299258567103353561158751113525390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_22fbcb41f9936e7d
  have hBridge2 : q11EdgeS004G021082P05AtanP5 = N3.frac (1224297683009432936927324969326881068872317855511369616090661571778327303637131485479729935970410268056640625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_99eb5eb7ad009bc5
  have hBridge3 : q11EdgeS004G021082P05AtanDown = N3.frac (-64385593415) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-64385593415 : Int) * (-64385593415 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4145504639401691362225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G021082P05AtanDown * q11EdgeS004G021082P05AtanDown) = N3.frac (4145504639401691362225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082P05AtanDown ^ 2) = (q11EdgeS004G021082P05AtanDown * q11EdgeS004G021082P05AtanDown) := pow_two q11EdgeS004G021082P05AtanDown
  have hBridge10 : (q11EdgeS004G021082P05AtanDown ^ 2) = N3.frac (4145504639401691362225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1224297683009432936927324969326881068872317855511369616090661571778327303637131485479729935970410268056640625 : Int) * (4145504639401691362225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (5075331724924345524848590420164237851165643366570799864721039375449020442757186056039092133526299258567103353561158751113525390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G021082P05AtanP5 * (q11EdgeS004G021082P05AtanDown ^ 2)) = N3.frac (5075331724924345524848590420164237851165643366570799864721039375449020442757186056039092133526299258567103353561158751113525390625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5075331724924345524848590420164237851165643366570799864721039375449020442757186056039092133526299258567103353561158751113525390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (5075331724924345524848590420164237851165643366570799864721039375449020442757186056039092133526299258567103353561158751113525390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G021082P05AtanP5 * (q11EdgeS004G021082P05AtanDown ^ 2)) = q11EdgeS004G021082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082P05AtanDown ^ 2) 5 q11EdgeS004G021082P05AtanP5 q11EdgeS004G021082P05AtanP6 q11EdgeS004G021082P05AtanP5_exact hBridge19
def q11EdgeS004G021082P05AtanSeries : QI := ⟨((-12648280742708375397006282693322350838315205550801017716618858817240296072418899587959220683038687839708114855041195339380090946450074155917807002911331859645 : Rat) / (63 * 2 ^ 520)), ((-12648280742511702071101078583443686571885051396739770505049881039979654910155093737095377432754159733777474605196704839919328936850605520485191624352562922307 : Rat) / (63 * 2 ^ 520))⟩
def q11EdgeS004G021082P05AtanShifted : QI := ⟨((60321390053874377884982152415953963447832324224527636258540630681996990856323387800690648180946554796614818549965996839167728160489001222579935207900348883041248928508799263 : Rat) / (30040740966796875 * 2 ^ 520)), ((60321390053968159034904258794591648495197552891420789972679121830571417165269869243060198819413177278710775771247680912588513512913765990446444035672851787751110722928645857 : Rat) / (30040740966796875 * 2 ^ 520))⟩
def q11EdgeS004G021082P05AtanPositive : QI := ⟨((101646253152049302013857759582089459595218061192019255886675999334971360136721051404552430185481139864552698536429613453916585895895549362050785139002777192273259345128319263 : Rat) / (30040740966796875 * 2 ^ 520)), ((101646253152143083164295424981470786987110367236162756467288611605797569150011151237397121896881498589042770797252627432088635901070404841101245684681257046389020382643492577 : Rat) / (30040740966796875 * 2 ^ 520))⟩
def q11EdgeS004G021082P05AtanValue : QI := ⟨((1083884024561 : Rat) / 1099511627776), ((1083884024563 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_dc0f9725618c085f : q11EdgeS004G021082P05AtanSeries.lo = N3.frac (-12648280742708375397006282693322350838315205550801017716618858817240296072418899587959220683038687839708114855041195339380090946450074155917807002911331859645) (((63 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G021082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9abc4e2a9532f5c1 : q11EdgeS004G021082P05AtanSeries.hi = N3.frac (-12648280742511702071101078583443686571885051396739770505049881039979654910155093737095377432754159733777474605196704839919328936850605520485191624352562922307) (((63 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G021082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082P05AtanSeries_exact : atser q11EdgeS004G021082P05AtanRatio = q11EdgeS004G021082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G021082P05AtanRatio q11EdgeS004G021082P05AtanDown q11EdgeS004G021082P05AtanUp q11EdgeS004G021082P05AtanH0 q11EdgeS004G021082P05AtanP6 q11EdgeS004G021082P05AtanSeries
    q11EdgeS004G021082P05AtanDown_exact q11EdgeS004G021082P05AtanUp_exact q11EdgeS004G021082P05AtanH0_exact q11EdgeS004G021082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G021082P05AtanDown = N3.frac (-64385593415) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G021082P05AtanUp = N3.frac (-32192796707) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G021082P05AtanH0 = N3.frac (162496174339192063168226227039108225079634046690886115048517905968105376511224481441549178040091824578976732002442928486963) (((63 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_77c4acc08bff5620
  have hBridge7 : q11EdgeS004G021082P05AtanP6 = N3.frac (5075331724924345524848590420164237851165643366570799864721039375449020442757186056039092133526299258567103353561158751113525390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_22fbcb41f9936e7d
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-64385593415 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64385593414 rfl
  have hBridge11 : q11EdgeS004G021082P05AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt14 : (((63 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt15 : (-64385593415 : Int) * (162496174339192063168226227039108225079634046690886115048517905968105376511224481441549178040091824578976732002442928486963 : Int) * (((63 * 2 ^ 440 : Nat) : Int) : Int) = (-10462412612496176478744410600879501484159623727230519589582786892009634729927190645889798465016798786607499423454709180303520846148645 : Int) * 1099511627776 * ((63 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G021082P05AtanDown * q11EdgeS004G021082P05AtanH0) = N3.frac (-10462412612496176478744410600879501484159623727230519589582786892009634729927190645889798465016798786607499423454709180303520846148645) (((63 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G021082P05AtanDown) = N3.frac (64385593415) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-64385593415) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (64385593415 : Int) * (5075331724924345524848590420164237851165643366570799864721039375449020442757186056039092133526299258567103353561158751113525390625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (326778244887229532597876122228558635808504397616919322901265843623866163287387462973640391454949194271717472016671759685464624308060302734375 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G021082P05AtanDown) * q11EdgeS004G021082P05AtanP6) = N3.frac (326778244887229532597876122228558635808504397616919322901265843623866163287387462973640391454949194271717472016671759685464624308060302734375) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (326778244887229532597876122228558635808504397616919322901265843623866163287387462973640391454949194271717472016671759685464624308060302734375 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (25136788068248425584452009402196818139115722893609178684712757201835858714414420228741568573457630328593651693590135360420355716004638671875 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G021082P05AtanDown) * q11EdgeS004G021082P05AtanP6) / (13 : Rat)) = N3.frac (25136788068248425584452009402196818139115722893609178684712757201835858714414420228741568573457630328593651693590135360420355716004638671875) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((63 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt32 : (((63 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt33 : ((-10462412612496176478744410600879501484159623727230519589582786892009634729927190645889798465016798786607499423454709180303520846148645 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (25136788068248425584452009402196818139115722893609178684712757201835858714414420228741568573457630328593651693590135360420355716004638671875 : Int) * ((63 * 2 ^ 440 : Nat) : Int)) * (((63 * 2 ^ 520 : Nat) : Int) : Int) = (-12648280742708375397006282693322350838315205550801017716618858817240296072418899587959220683038687839708114855041195339380090946450074155917807002911331859645 : Int) * ((63 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G021082P05AtanDown * q11EdgeS004G021082P05AtanH0) - (((-q11EdgeS004G021082P05AtanDown) * q11EdgeS004G021082P05AtanP6) / (13 : Rat))) = N3.frac (-12648280742708375397006282693322350838315205550801017716618858817240296072418899587959220683038687839708114855041195339380090946450074155917807002911331859645) (((63 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((63 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt36 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt37 : (((63 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt38 : ((-10462412612496176478744410600879501484159623727230519589582786892009634729927190645889798465016798786607499423454709180303520846148645 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (25136788068248425584452009402196818139115722893609178684712757201835858714414420228741568573457630328593651693590135360420355716004638671875 : Int) * ((63 * 2 ^ 440 : Nat) : Int)) * (((63 * 2 ^ 520 : Nat) : Int) : Int) = (-12648280742708372229770986094020727197362020874001932188037774222483781798611492156641022666821739018270474599379773936579977554093018742952986786326859203395 : Int) * ((63 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G021082P05AtanDown * q11EdgeS004G021082P05AtanH0) + (((-q11EdgeS004G021082P05AtanDown) * q11EdgeS004G021082P05AtanP6) / (13 : Rat))) = N3.frac (-12648280742708372229770986094020727197362020874001932188037774222483781798611492156641022666821739018270474599379773936579977554093018742952986786326859203395) (((63 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-32192796707 : Int) * 1099511627776 - (-64385593415 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G021082P05AtanUp - q11EdgeS004G021082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((63 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((63 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt48 : ((-12648280742708372229770986094020727197362020874001932188037774222483781798611492156641022666821739018270474599379773936579977554093018742952986786326859203395 : Int) * 1099511627776 + (1 : Int) * ((63 * 2 ^ 520 : Nat) : Int)) * (((63 * 2 ^ 520 : Nat) : Int) : Int) = (-12648280742511702071101078583443686571885051396739770505049881039979654910155093737095377432754159733777474605196704839919328936850605520485191624352562922307 : Int) * ((63 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G021082P05AtanDown * q11EdgeS004G021082P05AtanH0) + (((-q11EdgeS004G021082P05AtanDown) * q11EdgeS004G021082P05AtanP6) / (13 : Rat))) + (q11EdgeS004G021082P05AtanUp - q11EdgeS004G021082P05AtanDown)) = N3.frac (-12648280742511702071101078583443686571885051396739770505049881039979654910155093737095377432754159733777474605196704839919328936850605520485191624352562922307) (((63 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G021082P05AtanSeries.lo = N3.frac (-12648280742708375397006282693322350838315205550801017716618858817240296072418899587959220683038687839708114855041195339380090946450074155917807002911331859645) (((63 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dc0f9725618c085f
  have hBridge53 : q11EdgeS004G021082P05AtanSeries.hi = N3.frac (-12648280742511702071101078583443686571885051396739770505049881039979654910155093737095377432754159733777474605196704839919328936850605520485191624352562922307) (((63 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9abc4e2a9532f5c1
  have hInt54 : (((63 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt55 : (((63 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt56 : (-12648280742708375397006282693322350838315205550801017716618858817240296072418899587959220683038687839708114855041195339380090946450074155917807002911331859645 : Int) * ((63 * 2 ^ 520 : Nat) : Int) = (-12648280742708375397006282693322350838315205550801017716618858817240296072418899587959220683038687839708114855041195339380090946450074155917807002911331859645 : Int) * ((63 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G021082P05AtanDown * q11EdgeS004G021082P05AtanH0) - (((-q11EdgeS004G021082P05AtanDown) * q11EdgeS004G021082P05AtanP6) / (13 : Rat))) = q11EdgeS004G021082P05AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((63 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt59 : (((63 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt60 : (-12648280742511702071101078583443686571885051396739770505049881039979654910155093737095377432754159733777474605196704839919328936850605520485191624352562922307 : Int) * ((63 * 2 ^ 520 : Nat) : Int) = (-12648280742511702071101078583443686571885051396739770505049881039979654910155093737095377432754159733777474605196704839919328936850605520485191624352562922307 : Int) * ((63 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G021082P05AtanDown * q11EdgeS004G021082P05AtanH0) + (((-q11EdgeS004G021082P05AtanDown) * q11EdgeS004G021082P05AtanP6) / (13 : Rat))) + (q11EdgeS004G021082P05AtanUp - q11EdgeS004G021082P05AtanDown)) = q11EdgeS004G021082P05AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_e0886e6c550c8592 : q11EdgeS004G021082P05AtanShifted.lo = N3.frac (60321390053874377884982152415953963447832324224527636258540630681996990856323387800690648180946554796614818549965996839167728160489001222579935207900348883041248928508799263) (((30040740966796875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G021082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_65b1152c485afaf1 : q11EdgeS004G021082P05AtanShifted.hi = N3.frac (60321390053968159034904258794591648495197552891420789972679121830571417165269869243060198819413177278710775771247680912588513512913765990446444035672851787751110722928645857) (((30040740966796875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G021082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082P05AtanShifted_exact : atanS q11EdgeS004G021082P05AtanReduced = q11EdgeS004G021082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G021082P05AtanReduced q11EdgeS004G021082P05AtanRatio q11EdgeS004G021082P05AtanIndex q11EdgeS004G021082P05AtanSeries q11EdgeS004G021082P05AtanShifted
    q11EdgeS004G021082P05AtanIndex_exact q11EdgeS004G021082P05AtanRatio_exact q11EdgeS004G021082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G021082P05AtanSeries.lo = N3.frac (-12648280742708375397006282693322350838315205550801017716618858817240296072418899587959220683038687839708114855041195339380090946450074155917807002911331859645) (((63 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dc0f9725618c085f
  have hBridge9 : q11EdgeS004G021082P05AtanSeries.hi = N3.frac (-12648280742511702071101078583443686571885051396739770505049881039979654910155093737095377432754159733777474605196704839919328936850605520485191624352562922307) (((63 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9abc4e2a9532f5c1
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((63 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt12 : (((30040740966796875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 30040740966796875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 30040740966796874)
  have hInt13 : ((643501108793284386802 : Int) * ((63 * 2 ^ 520 : Nat) : Int) + (-12648280742708375397006282693322350838315205550801017716618858817240296072418899587959220683038687839708114855041195339380090946450074155917807002911331859645 : Int) * 1000000000000000000000) * (((30040740966796875 * 2 ^ 520 : Nat) : Int) : Int) = (60321390053874377884982152415953963447832324224527636258540630681996990856323387800690648180946554796614818549965996839167728160489001222579935207900348883041248928508799263 : Int) * 1000000000000000000000 * ((63 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G021082P05AtanSeries.lo) = N3.frac (60321390053874377884982152415953963447832324224527636258540630681996990856323387800690648180946554796614818549965996839167728160489001222579935207900348883041248928508799263) (((30040740966796875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((63 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt17 : (((30040740966796875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 30040740966796875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 30040740966796874)
  have hInt18 : ((643501108793284386803 : Int) * ((63 * 2 ^ 520 : Nat) : Int) + (-12648280742511702071101078583443686571885051396739770505049881039979654910155093737095377432754159733777474605196704839919328936850605520485191624352562922307 : Int) * 1000000000000000000000) * (((30040740966796875 * 2 ^ 520 : Nat) : Int) : Int) = (60321390053968159034904258794591648495197552891420789972679121830571417165269869243060198819413177278710775771247680912588513512913765990446444035672851787751110722928645857 : Int) * 1000000000000000000000 * ((63 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G021082P05AtanSeries.hi) = N3.frac (60321390053968159034904258794591648495197552891420789972679121830571417165269869243060198819413177278710775771247680912588513512913765990446444035672851787751110722928645857) (((30040740966796875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G021082P05AtanShifted.lo = N3.frac (60321390053874377884982152415953963447832324224527636258540630681996990856323387800690648180946554796614818549965996839167728160489001222579935207900348883041248928508799263) (((30040740966796875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e0886e6c550c8592
  have hBridge21 : q11EdgeS004G021082P05AtanShifted.hi = N3.frac (60321390053968159034904258794591648495197552891420789972679121830571417165269869243060198819413177278710775771247680912588513512913765990446444035672851787751110722928645857) (((30040740966796875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_65b1152c485afaf1
  have hInt22 : (((30040740966796875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 30040740966796875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 30040740966796874)
  have hInt23 : (((30040740966796875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 30040740966796875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 30040740966796874)
  have hInt24 : (60321390053874377884982152415953963447832324224527636258540630681996990856323387800690648180946554796614818549965996839167728160489001222579935207900348883041248928508799263 : Int) * ((30040740966796875 * 2 ^ 520 : Nat) : Int) = (60321390053874377884982152415953963447832324224527636258540630681996990856323387800690648180946554796614818549965996839167728160489001222579935207900348883041248928508799263 : Int) * ((30040740966796875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G021082P05AtanSeries.lo) = q11EdgeS004G021082P05AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((30040740966796875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 30040740966796875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 30040740966796874)
  have hInt27 : (((30040740966796875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 30040740966796875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 30040740966796874)
  have hInt28 : (60321390053968159034904258794591648495197552891420789972679121830571417165269869243060198819413177278710775771247680912588513512913765990446444035672851787751110722928645857 : Int) * ((30040740966796875 * 2 ^ 520 : Nat) : Int) = (60321390053968159034904258794591648495197552891420789972679121830571417165269869243060198819413177278710775771247680912588513512913765990446444035672851787751110722928645857 : Int) * ((30040740966796875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G021082P05AtanSeries.hi) = q11EdgeS004G021082P05AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G021082P05AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_8d081f1e851ceb00 : q11EdgeS004G021082P05AtanPositive.lo = N3.frac (101646253152049302013857759582089459595218061192019255886675999334971360136721051404552430185481139864552698536429613453916585895895549362050785139002777192273259345128319263) (((30040740966796875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G021082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0b65c464805c3e7a : q11EdgeS004G021082P05AtanPositive.hi = N3.frac (101646253152143083164295424981470786987110367236162756467288611605797569150011151237397121896881498589042770797252627432088635901070404841101245684681257046389020382643492577) (((30040740966796875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G021082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082P05AtanPositive_exact : atanP q11EdgeS004G021082P05AtanMagnitude = q11EdgeS004G021082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G021082P05AtanMagnitude q11EdgeS004G021082P05AtanReduced q11EdgeS004G021082P05AtanShifted q11EdgeS004G021082P05AtanPositive
    q11EdgeS004G021082P05AtanReduced_exact q11EdgeS004G021082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G021082P05AtanMagnitude = N3.frac (856465453399284898957) (567281573762500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (567281573762500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 567281573762499999999 rfl
  have hInt7 : (1 : Int) * 567281573762500000000 < (856465453399284898957 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 289183879636784898956 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G021082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G021082P05AtanShifted.lo = N3.frac (60321390053874377884982152415953963447832324224527636258540630681996990856323387800690648180946554796614818549965996839167728160489001222579935207900348883041248928508799263) (((30040740966796875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e0886e6c550c8592
  have hBridge24 : q11EdgeS004G021082P05AtanShifted.hi = N3.frac (60321390053968159034904258794591648495197552891420789972679121830571417165269869243060198819413177278710775771247680912588513512913765990446444035672851787751110722928645857) (((30040740966796875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_65b1152c485afaf1
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((30040740966796875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 30040740966796875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 30040740966796874)
  have hInt32 : (((30040740966796875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 30040740966796875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 30040740966796874)
  have hInt33 : ((157079632679489661923 : Int) * ((30040740966796875 * 2 ^ 520 : Nat) : Int) - (60321390053968159034904258794591648495197552891420789972679121830571417165269869243060198819413177278710775771247680912588513512913765990446444035672851787751110722928645857 : Int) * 100000000000000000000) * (((30040740966796875 * 2 ^ 520 : Nat) : Int) : Int) = (101646253152049302013857759582089459595218061192019255886675999334971360136721051404552430185481139864552698536429613453916585895895549362050785139002777192273259345128319263 : Int) * 100000000000000000000 * ((30040740966796875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G021082P05AtanShifted.hi) = N3.frac (101646253152049302013857759582089459595218061192019255886675999334971360136721051404552430185481139864552698536429613453916585895895549362050785139002777192273259345128319263) (((30040740966796875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((30040740966796875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 30040740966796875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 30040740966796874)
  have hInt42 : (((30040740966796875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 30040740966796875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 30040740966796874)
  have hInt43 : ((314159265358979323847 : Int) * ((30040740966796875 * 2 ^ 520 : Nat) : Int) - (60321390053874377884982152415953963447832324224527636258540630681996990856323387800690648180946554796614818549965996839167728160489001222579935207900348883041248928508799263 : Int) * 200000000000000000000) * (((30040740966796875 * 2 ^ 520 : Nat) : Int) : Int) = (101646253152143083164295424981470786987110367236162756467288611605797569150011151237397121896881498589042770797252627432088635901070404841101245684681257046389020382643492577 : Int) * 200000000000000000000 * ((30040740966796875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G021082P05AtanShifted.lo) = N3.frac (101646253152143083164295424981470786987110367236162756467288611605797569150011151237397121896881498589042770797252627432088635901070404841101245684681257046389020382643492577) (((30040740966796875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G021082P05AtanPositive.lo = N3.frac (101646253152049302013857759582089459595218061192019255886675999334971360136721051404552430185481139864552698536429613453916585895895549362050785139002777192273259345128319263) (((30040740966796875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8d081f1e851ceb00
  have hBridge46 : q11EdgeS004G021082P05AtanPositive.hi = N3.frac (101646253152143083164295424981470786987110367236162756467288611605797569150011151237397121896881498589042770797252627432088635901070404841101245684681257046389020382643492577) (((30040740966796875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0b65c464805c3e7a
  have hInt47 : (((30040740966796875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 30040740966796875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 30040740966796874)
  have hInt48 : (((30040740966796875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 30040740966796875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 30040740966796874)
  have hInt49 : (101646253152049302013857759582089459595218061192019255886675999334971360136721051404552430185481139864552698536429613453916585895895549362050785139002777192273259345128319263 : Int) * ((30040740966796875 * 2 ^ 520 : Nat) : Int) = (101646253152049302013857759582089459595218061192019255886675999334971360136721051404552430185481139864552698536429613453916585895895549362050785139002777192273259345128319263 : Int) * ((30040740966796875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G021082P05AtanShifted.hi) = q11EdgeS004G021082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((30040740966796875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 30040740966796875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 30040740966796874)
  have hInt52 : (((30040740966796875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 30040740966796875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 30040740966796874)
  have hInt53 : (101646253152143083164295424981470786987110367236162756467288611605797569150011151237397121896881498589042770797252627432088635901070404841101245684681257046389020382643492577 : Int) * ((30040740966796875 * 2 ^ 520 : Nat) : Int) = (101646253152143083164295424981470786987110367236162756467288611605797569150011151237397121896881498589042770797252627432088635901070404841101245684681257046389020382643492577 : Int) * ((30040740966796875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G021082P05AtanShifted.lo) = q11EdgeS004G021082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G021082P05AtanValue_exact : atanI q11EdgeS004G021082P05AtanArgument = q11EdgeS004G021082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G021082P05AtanArgument q11EdgeS004G021082P05AtanMagnitude q11EdgeS004G021082P05AtanPositive q11EdgeS004G021082P05AtanValue
    q11EdgeS004G021082P05AtanMagnitude_exact q11EdgeS004G021082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G021082P05AtanArgument = N3.frac (856465453399284898957) (567281573762500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (567281573762500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 567281573762499999999 rfl
  have hInt7 : (0 : Int) * 567281573762500000000 ≤ (856465453399284898957 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 856465453399284898957 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G021082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G021082P05AtanPositive.lo = N3.frac (101646253152049302013857759582089459595218061192019255886675999334971360136721051404552430185481139864552698536429613453916585895895549362050785139002777192273259345128319263) (((30040740966796875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8d081f1e851ceb00
  have hBridge10 : q11EdgeS004G021082P05AtanPositive.hi = N3.frac (101646253152143083164295424981470786987110367236162756467288611605797569150011151237397121896881498589042770797252627432088635901070404841101245684681257046389020382643492577) (((30040740966796875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0b65c464805c3e7a
  have hInt11 : 0 < ((30040740966796875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 30040740966796875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 30040740966796874)
  have hInt12 : (1083884024561 : Int) * ((30040740966796875 * 2 ^ 520 : Nat) : Int) ≤ (101646253152049302013857759582089459595218061192019255886675999334971360136721051404552430185481139864552698536429613453916585895895549362050785139002777192273259345128319263 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 71669399464108168799158081349255338583841272132702833632034635136948005745846617960103963017556234485045804789438680952626092629507217478490727101104328359042088456146649088 rfl
  have hInt13 : (101646253152049302013857759582089459595218061192019255886675999334971360136721051404552430185481139864552698536429613453916585895895549362050785139002777192273259345128319263 : Int) * 1099511627776 < ((1083884024561 : Int)+1) * ((30040740966796875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 31442404684620300106257394100814034710982952317653707236689042958080208840900630518719044890709746465207125760579461284164250951688172402689121517961015640957911543853350911 rfl
  have hBridge14 : (rdn q11EdgeS004G021082P05AtanPositive.lo) = N3.frac (1083884024561) 1099511627776 := root129_rdn_cert (1083884024561 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((30040740966796875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 30040740966796875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 30040740966796874)
  have hInt16 : ((1083884024563 : Int)-1) * ((30040740966796875 * 2 ^ 520 : Nat) : Int) < (101646253152143083164295424981470786987110367236162756467288611605797569150011151237397121896881498589042770797252627432088635901070404841101245684681257046389020382643492577 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 71671060687803117988739029898272048775600682802520717934987785647720275675711861683984592703692720584169406821772572892510320324635969018721465214082415854388901231043018751 rfl
  have hInt17 : (101646253152143083164295424981470786987110367236162756467288611605797569150011151237397121896881498589042770797252627432088635901070404841101245684681257046389020382643492577 : Int) * 1099511627776 ≤ (1083884024563 : Int) * ((30040740966796875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 31440743460925350916676445551797324519223541647835822933735892447307938911035386794838415204573260366083523728245569344280023256559420862458383404982928145611098768956981248 rfl
  have hBridge18 : (rup q11EdgeS004G021082P05AtanPositive.hi) = N3.frac (1083884024563) 1099511627776 := root129_rup_cert (1083884024563 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G021082P05AtanValue.lo = N3.frac (1083884024561) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G021082P05AtanValue.hi = N3.frac (1083884024563) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1083884024561 : Int) * 1099511627776 = (1083884024561 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G021082P05AtanPositive.lo) = q11EdgeS004G021082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1083884024563 : Int) * 1099511627776 = (1083884024563 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G021082P05AtanPositive.hi) = q11EdgeS004G021082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G021082P05 : EV := ⟨⟨((5156267737 : Rat) / 1099511627776), ((5156267741 : Rat) / 1099511627776)⟩, ⟨((771905568813 : Rat) / 2199023255552), ((771905568815 : Rat) / 2199023255552)⟩, ⟨((1083884024561 : Rat) / 1099511627776), ((1083884024563 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G021082P05AtU_exact : edge q11EdgeS004G021082P05U q11EdgeS004G021082Y = q11EdgeS004G021082P05 := by
  refine q11Edge082_exact q11EdgeS004G021082P05U q11EdgeS004G021082Y q11EdgeS004G021082P05LogArgument q11EdgeS004G021082P05AtanArgument q11EdgeS004G021082P05LogValue q11EdgeS004G021082P05AtanValue q11EdgeS004G021082P05
    q11EdgeS004G021082P05LogArgument_exact q11EdgeS004G021082P05AtanArgument_exact q11EdgeS004G021082P05LogValue_exact q11EdgeS004G021082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G021082P05U = N3.frac (856465453399284898957) (723185277605067402500) := rfl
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
  have hInt17 : 0 < (723185277605067402500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 723185277605067402499 rfl
  have hInt18 : (0 : Int) * 723185277605067402500 ≤ (856465453399284898957 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 856465453399284898957 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G021082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (289274111042026961 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 289274111042026960 rfl
  have hInt22 : (0 : Int) * 289274111042026961 ≤ (226912629505000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 226912629505000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G021082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G021082P05LogValue.lo = N3.frac (771905568813) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G021082P05LogValue.hi = N3.frac (771905568815) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (771905568813 : Int) * (2199023255552 : Int) = (771905568813 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082P05LogValue.lo) = N3.frac (771905568813) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (771905568815 : Int) * (2199023255552 : Int) = (771905568815 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082P05LogValue.hi) = N3.frac (771905568815) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G021082P05AtanValue.lo = N3.frac (1083884024561) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G021082P05AtanValue.hi = N3.frac (1083884024563) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((771905568813 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1427117686739 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082P05LogValue.lo) - (1 : Rat)) = N3.frac (-1427117686739) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (723185277605067402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1590301243526372197177942343680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (856465453399284898957 : Int) * (-1427117686739 : Int) * (1590301243526372197177942343680000 : Int) = (-1222276996627056269116329193831223 : Int) * 723185277605067402500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G021082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082P05LogValue.lo) - (1 : Rat))) = N3.frac (-1222276996627056269116329193831223) (1590301243526372197177942343680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (289274111042026961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4969691386019913116181069824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (226912629505000000 : Int) * (1083884024561 : Int) * (4969691386019913116181069824 : Int) = (3842921470181226769879765625 : Int) * 289274111042026961 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G021082Y * q11EdgeS004G021082P05AtanValue.lo) = N3.frac (3842921470181226769879765625) (4969691386019913116181069824) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1590301243526372197177942343680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4969691386019913116181069824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1590301243526372197177942343680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1222276996627056269116329193831223 : Int) * 4969691386019913116181069824 + (3842921470181226769879765625 : Int) * 1590301243526372197177942343680000) * (1590301243526372197177942343680000 : Int) = (7457873830936297245195806168777 : Int) * 1590301243526372197177942343680000 * 4969691386019913116181069824 := rfl
  have hBridge57 : ((q11EdgeS004G021082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS004G021082Y * q11EdgeS004G021082P05AtanValue.lo)) = N3.frac (7457873830936297245195806168777) (1590301243526372197177942343680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((771905568815 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1427117686737 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082P05LogValue.hi) - (1 : Rat)) = N3.frac (-1427117686737) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (723185277605067402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1590301243526372197177942343680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (856465453399284898957 : Int) * (-1427117686737 : Int) * (1590301243526372197177942343680000 : Int) = (-1222276996625343338209530624033309 : Int) * 723185277605067402500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G021082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082P05LogValue.hi) - (1 : Rat))) = N3.frac (-1222276996625343338209530624033309) (1590301243526372197177942343680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (289274111042026961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4969691386019913116181069824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (226912629505000000 : Int) * (1083884024563 : Int) * (4969691386019913116181069824 : Int) = (3842921470188317789551796875 : Int) * 289274111042026961 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G021082Y * q11EdgeS004G021082P05AtanValue.hi) = N3.frac (3842921470188317789551796875) (4969691386019913116181069824) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1590301243526372197177942343680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4969691386019913116181069824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1590301243526372197177942343680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1222276996625343338209530624033309 : Int) * 4969691386019913116181069824 + (3842921470188317789551796875 : Int) * 1590301243526372197177942343680000) * (1590301243526372197177942343680000 : Int) = (7457873834918354447044375966691 : Int) * 1590301243526372197177942343680000 * 4969691386019913116181069824 := rfl
  have hBridge77 : ((q11EdgeS004G021082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS004G021082Y * q11EdgeS004G021082P05AtanValue.hi)) = N3.frac (7457873834918354447044375966691) (1590301243526372197177942343680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1590301243526372197177942343680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5156267737 : Int) * 1590301243526372197177942343680000 ≤ (7457873830936297245195806168777 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1494788141264998881717231604989952 rfl
  have hInt80 : (7457873830936297245195806168777 : Int) * 1099511627776 < ((5156267737 : Int)+1) * 1590301243526372197177942343680000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 95513102261373315460710738690047 rfl
  have hBridge81 : (rdn ((q11EdgeS004G021082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS004G021082Y * q11EdgeS004G021082P05AtanValue.lo))) = N3.frac (5156267737) 1099511627776 := root129_rdn_cert (5156267737 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1590301243526372197177942343680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5156267741 : Int)-1) * 1590301243526372197177942343680000 < (7457873834918354447044375966691 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1102202606587547064945378083209215 rfl
  have hInt84 : (7457873834918354447044375966691 : Int) * 1099511627776 ≤ (5156267741 : Int) * 1590301243526372197177942343680000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 488098636938825132232564260470784 rfl
  have hBridge85 : (rup ((q11EdgeS004G021082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS004G021082Y * q11EdgeS004G021082P05AtanValue.hi))) = N3.frac (5156267741) 1099511627776 := root129_rup_cert (5156267741 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G021082P05.g.lo = N3.frac (5156267737) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5156267737 : Int) * 1099511627776 = (5156267737 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G021082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS004G021082Y * q11EdgeS004G021082P05AtanValue.lo))) = q11EdgeS004G021082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G021082P05.g.hi = N3.frac (5156267741) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5156267741 : Int) * 1099511627776 = (5156267741 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G021082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS004G021082Y * q11EdgeS004G021082P05AtanValue.hi))) = q11EdgeS004G021082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G021082P05.l.lo = N3.frac (771905568813) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (771905568813 : Int) * 2199023255552 = (771905568813 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082P05LogValue.lo) = q11EdgeS004G021082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G021082P05.l.hi = N3.frac (771905568815) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (771905568815 : Int) * 2199023255552 = (771905568815 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082P05LogValue.hi) = q11EdgeS004G021082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G021082P05.a.lo = N3.frac (1083884024561) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1083884024561 : Int) * 1099511627776 = (1083884024561 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G021082P05AtanValue.lo = q11EdgeS004G021082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G021082P05.a.hi = N3.frac (1083884024563) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1083884024563 : Int) * 1099511627776 = (1083884024563 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G021082P05AtanValue.hi = q11EdgeS004G021082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G021082P05_exact : edge (q11EdgeS004G021082X - pinnedEdge 5) q11EdgeS004G021082Y = q11EdgeS004G021082P05 := by
  rw [q11EdgeS004G021082P05U_exact]
  exact q11EdgeS004G021082P05AtU_exact

end Li2Lean.P0.Q11Data
end
