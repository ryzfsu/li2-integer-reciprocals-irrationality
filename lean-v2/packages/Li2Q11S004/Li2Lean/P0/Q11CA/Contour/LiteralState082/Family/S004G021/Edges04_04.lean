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
def q11EdgeS004G021082P04U : Rat := ((1893727226199836648539 : Rat) / 1446370555210134805000)
def q11EdgeS004G021082P04LogArgument : Rat := ((4873436342972362193847354531727299810834521 : Rat) / 2091987782978873614109490186272388025000000)
def q11EdgeS004G021082P04AtanArgument : Rat := ((1893727226199836648539 : Rat) / 1134563147525000000000)
theorem q11EdgeS004G021082P04U_exact : q11EdgeS004G021082X - pinnedEdge 4 = q11EdgeS004G021082P04U := by
  have hBridge1 : q11EdgeS004G021082X = N3.frac (2978505142607437752289) (1446370555210134805000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1446370555210134805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1446370555210134805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((2978505142607437752289 : Int) * 32 - (24 : Int) * 1446370555210134805000) * (1446370555210134805000 : Int) = (1893727226199836648539 : Int) * 1446370555210134805000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G021082X - pinnedEdge 4) = N3.frac (1893727226199836648539) (1446370555210134805000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G021082P04U = N3.frac (1893727226199836648539) (1446370555210134805000) := rfl
  have hInt9 : (1446370555210134805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1446370555210134805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1893727226199836648539 : Int) * 1446370555210134805000 = (1893727226199836648539 : Int) * 1446370555210134805000 := rfl
  have hBridge12 : (q11EdgeS004G021082X - pinnedEdge 4) = q11EdgeS004G021082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G021082P04LogArgument_exact : q11EdgeS004G021082P04U ^ 2 + q11EdgeS004G021082Y ^ 2 = q11EdgeS004G021082P04LogArgument := by
  have hBridge1 : q11EdgeS004G021082P04U = N3.frac (1893727226199836648539) (1446370555210134805000) := rfl
  have hInt2 : (1446370555210134805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1446370555210134805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2091987782978873614109490186272388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1893727226199836648539 : Int) * (1893727226199836648539 : Int) * (2091987782978873614109490186272388025000000 : Int) = (3586202807250527280221729531727299810834521 : Int) * 1446370555210134805000 * 1446370555210134805000 := rfl
  have hBridge6 : (q11EdgeS004G021082P04U * q11EdgeS004G021082P04U) = N3.frac (3586202807250527280221729531727299810834521) (2091987782978873614109490186272388025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P04U ^ 2) = (q11EdgeS004G021082P04U * q11EdgeS004G021082P04U) := pow_two q11EdgeS004G021082P04U
  have hBridge8 : (q11EdgeS004G021082P04U ^ 2) = N3.frac (3586202807250527280221729531727299810834521) (2091987782978873614109490186272388025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082Y = N3.frac (226912629505000000) (289274111042026961) := rfl
  have hInt10 : (289274111042026961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (289274111042026961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (83679511319154944564379607450895521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (226912629505000000 : Int) * (226912629505000000 : Int) * (83679511319154944564379607450895521 : Int) = (51489341428873396545025000000000000 : Int) * 289274111042026961 * 289274111042026961 := rfl
  have hBridge14 : (q11EdgeS004G021082Y * q11EdgeS004G021082Y) = N3.frac (51489341428873396545025000000000000) (83679511319154944564379607450895521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G021082Y ^ 2) = (q11EdgeS004G021082Y * q11EdgeS004G021082Y) := pow_two q11EdgeS004G021082Y
  have hBridge16 : (q11EdgeS004G021082Y ^ 2) = N3.frac (51489341428873396545025000000000000) (83679511319154944564379607450895521) := hBridge15.trans hBridge14
  have hInt17 : (2091987782978873614109490186272388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (83679511319154944564379607450895521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2091987782978873614109490186272388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((3586202807250527280221729531727299810834521 : Int) * 83679511319154944564379607450895521 + (51489341428873396545025000000000000 : Int) * 2091987782978873614109490186272388025000000) * (2091987782978873614109490186272388025000000 : Int) = (4873436342972362193847354531727299810834521 : Int) * 2091987782978873614109490186272388025000000 * 83679511319154944564379607450895521 := rfl
  have hBridge21 : ((q11EdgeS004G021082P04U ^ 2) + (q11EdgeS004G021082Y ^ 2)) = N3.frac (4873436342972362193847354531727299810834521) (2091987782978873614109490186272388025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G021082P04LogArgument = N3.frac (4873436342972362193847354531727299810834521) (2091987782978873614109490186272388025000000) := rfl
  have hInt23 : (2091987782978873614109490186272388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2091987782978873614109490186272388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4873436342972362193847354531727299810834521 : Int) * 2091987782978873614109490186272388025000000 = (4873436342972362193847354531727299810834521 : Int) * 2091987782978873614109490186272388025000000 := rfl
  have hBridge26 : ((q11EdgeS004G021082P04U ^ 2) + (q11EdgeS004G021082Y ^ 2)) = q11EdgeS004G021082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G021082P04AtanArgument_exact : q11EdgeS004G021082P04U / q11EdgeS004G021082Y = q11EdgeS004G021082P04AtanArgument := by
  have hBridge1 : q11EdgeS004G021082P04U = N3.frac (1893727226199836648539) (1446370555210134805000) := rfl
  have hBridge2 : q11EdgeS004G021082Y = N3.frac (226912629505000000) (289274111042026961) := rfl
  have hInt3 : (1446370555210134805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (289274111042026961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1134563147525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (226912629505000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1893727226199836648539 : Int) * 289274111042026961 * (1134563147525000000000 : Int) = (1893727226199836648539 : Int) * 1446370555210134805000 * (226912629505000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G021082P04U / q11EdgeS004G021082Y) = N3.frac (1893727226199836648539) (1134563147525000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G021082P04AtanArgument = N3.frac (1893727226199836648539) (1134563147525000000000) := rfl
  have hInt10 : (1134563147525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1134563147525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1893727226199836648539 : Int) * 1134563147525000000000 = (1893727226199836648539 : Int) * 1134563147525000000000 := rfl
  have hBridge13 : (q11EdgeS004G021082P04U / q11EdgeS004G021082Y) = q11EdgeS004G021082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G021082P04LogK : Int := 1
def q11EdgeS004G021082P04LogDown : Rat := ((5002717961 : Rat) / 4294967296)
def q11EdgeS004G021082P04LogUp : Rat := ((1280695798017 : Rat) / 1099511627776)
def q11EdgeS004G021082P04LogY : Rat := ((707750665 : Rat) / 9297685257)
theorem q11EdgeS004G021082P04LogK_exact : logRed q11EdgeS004G021082P04LogArgument = q11EdgeS004G021082P04LogK := by
  have hBridge1 : q11EdgeS004G021082P04LogArgument = N3.frac (4873436342972362193847354531727299810834521) (2091987782978873614109490186272388025000000) := rfl
  have hInt2 : (2091987782978873614109490186272388025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (544301150457583331061234196950040531347881 : Int) * 4873436342972362193847354531727299810834521 + (-1267988766351434479597332706209042036514383 : Int) * 2091987782978873614109490186272388025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G021082P04LogArgument.num = (4873436342972362193847354531727299810834521 : Int) ∧ q11EdgeS004G021082P04LogArgument.den = (2091987782978873614109490186272388025000000 : Nat) := N3.canonical hInt2 (544301150457583331061234196950040531347881) (-1267988766351434479597332706209042036514383) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4873436342972362193847354531727299810834521 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4873436342972362193847354531727299810834521 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4873436342972362193847354531727299810834521 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 2091987782978873614109490186272388025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (2091987782978873614109490186272388025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 2091987782978873614109490186272388025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (2091987782978873614109490186272388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4183975565957747228218980372544776050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4873436342972362193847354531727299810834521 : Int) * 1 * (4183975565957747228218980372544776050000000 : Int) = (4873436342972362193847354531727299810834521 : Int) * 2091987782978873614109490186272388025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G021082P04LogArgument / pow2z (1 : Int)) = N3.frac (4873436342972362193847354531727299810834521) (4183975565957747228218980372544776050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (4183975565957747228218980372544776050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4183975565957747228218980372544776049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (4873436342972362193847354531727299810834521 : Int) * 3 ≤ (4 : Int) * 4183975565957747228218980372544776050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2115593234913902331333857894997204767496437 rfl
  have hBridge42 : (q11EdgeS004G021082P04LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (4183975565957747228218980372544776050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4183975565957747228218980372544776049999999 rfl
  have hInt45 : (2 : Int) * 4183975565957747228218980372544776050000000 ≤ (4873436342972362193847354531727299810834521 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6252357897001592125104102850092347332503563 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G021082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G021082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G021082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4873436342972362193847354531727299810834521 : Int) - (Nat.log2 2091987782978873614109490186272388025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G021082P04LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G021082P04LogDown_exact : rdn (q11EdgeS004G021082P04LogArgument / pow2z q11EdgeS004G021082P04LogK) = q11EdgeS004G021082P04LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G021082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G021082P04LogK]
  have hBridge8 : pow2z q11EdgeS004G021082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082P04LogArgument = N3.frac (4873436342972362193847354531727299810834521) (2091987782978873614109490186272388025000000) := rfl
  have hInt10 : (2091987782978873614109490186272388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4183975565957747228218980372544776050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4873436342972362193847354531727299810834521 : Int) * 1 * (4183975565957747228218980372544776050000000 : Int) = (4873436342972362193847354531727299810834521 : Int) * 2091987782978873614109490186272388025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G021082P04LogArgument / pow2z q11EdgeS004G021082P04LogK) = N3.frac (4873436342972362193847354531727299810834521) (4183975565957747228218980372544776050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (4183975565957747228218980372544776050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1280695798016 : Int) * 4183975565957747228218980372544776050000000 ≤ (4873436342972362193847354531727299810834521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 556244155428090636780711901086748883255296 rfl
  have hInt18 : (4873436342972362193847354531727299810834521 : Int) * 1099511627776 < ((1280695798016 : Int)+1) * 4183975565957747228218980372544776050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3627731410529656591438268471458027166744703 rfl
  have hBridge19 : (rdn (q11EdgeS004G021082P04LogArgument / pow2z q11EdgeS004G021082P04LogK)) = N3.frac (1280695798016) 1099511627776 := root129_rdn_cert (1280695798016 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G021082P04LogDown = N3.frac (5002717961) (4294967296) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1280695798016 : Int) * 4294967296 = (5002717961 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G021082P04LogArgument / pow2z q11EdgeS004G021082P04LogK)) = q11EdgeS004G021082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G021082P04LogUp_exact : rup (q11EdgeS004G021082P04LogArgument / pow2z q11EdgeS004G021082P04LogK) = q11EdgeS004G021082P04LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G021082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G021082P04LogK]
  have hBridge8 : pow2z q11EdgeS004G021082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082P04LogArgument = N3.frac (4873436342972362193847354531727299810834521) (2091987782978873614109490186272388025000000) := rfl
  have hInt10 : (2091987782978873614109490186272388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4183975565957747228218980372544776050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4873436342972362193847354531727299810834521 : Int) * 1 * (4183975565957747228218980372544776050000000 : Int) = (4873436342972362193847354531727299810834521 : Int) * 2091987782978873614109490186272388025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G021082P04LogArgument / pow2z q11EdgeS004G021082P04LogK) = N3.frac (4873436342972362193847354531727299810834521) (4183975565957747228218980372544776050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (4183975565957747228218980372544776050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1280695798017 : Int)-1) * 4183975565957747228218980372544776050000000 < (4873436342972362193847354531727299810834521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 556244155428090636780711901086748883255295 rfl
  have hInt18 : (4873436342972362193847354531727299810834521 : Int) * 1099511627776 ≤ (1280695798017 : Int) * 4183975565957747228218980372544776050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3627731410529656591438268471458027166744704 rfl
  have hBridge19 : (rup (q11EdgeS004G021082P04LogArgument / pow2z q11EdgeS004G021082P04LogK)) = N3.frac (1280695798017) 1099511627776 := root129_rup_cert (1280695798017 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G021082P04LogUp = N3.frac (1280695798017) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1280695798017 : Int) * 1099511627776 = (1280695798017 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G021082P04LogArgument / pow2z q11EdgeS004G021082P04LogK)) = q11EdgeS004G021082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G021082P04LogY_exact : logCoordinate q11EdgeS004G021082P04LogDown = q11EdgeS004G021082P04LogY := by
  have hBridge1 : q11EdgeS004G021082P04LogDown = N3.frac (5002717961) (4294967296) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((5002717961 : Int) * 1 - (1 : Int) * 4294967296) * (4294967296 : Int) = (707750665 : Int) * 4294967296 * 1 := rfl
  have hBridge7 : (q11EdgeS004G021082P04LogDown - (1 : Rat)) = N3.frac (707750665) (4294967296) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((5002717961 : Int) * 1 + (1 : Int) * 4294967296) * (4294967296 : Int) = (9297685257 : Int) * 4294967296 * 1 := rfl
  have hBridge13 : (q11EdgeS004G021082P04LogDown + (1 : Rat)) = N3.frac (9297685257) (4294967296) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9297685257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9297685257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (707750665 : Int) * 4294967296 * (9297685257 : Int) = (707750665 : Int) * 4294967296 * (9297685257 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G021082P04LogDown - (1 : Rat)) / (q11EdgeS004G021082P04LogDown + (1 : Rat))) = N3.frac (707750665) (9297685257) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G021082P04LogDown = ((q11EdgeS004G021082P04LogDown - (1 : Rat)) / (q11EdgeS004G021082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G021082P04LogDown = N3.frac (707750665) (9297685257) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G021082P04LogY = N3.frac (707750665) (9297685257) := rfl
  have hInt23 : (9297685257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (9297685257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (707750665 : Int) * 9297685257 = (707750665 : Int) * 9297685257 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G021082P04LogDown = q11EdgeS004G021082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G021082P04LogH0 : Rat := ((17736208225434793959109347647098294802911964687466909442852073951561662310187469651241334774718430188 : Rat) / 17701898044939443119993477035627544607818586828673643878820251855857756281800933337840966778354935913)
def q11EdgeS004G021082P04LogH1 : Rat := ((68495561555892559840172476332159148402282864964377616263159423311874860904629139 : Rat) / 204771802959629900462700618531702608008926255327379282453891973166692156947382937)
def q11EdgeS004G021082P04LogH2 : Rat := ((2378605190054468671178691367735484514736041256348807798693088 : Rat) / 11843783977539267706130161956509302775536000756585255714403565)
def q11EdgeS004G021082P04LogH3 : Rat := ((3932193332447203121996977377858891991291 : Rat) / 27401276324020193987331395741601731398137)
def q11EdgeS004G021082P04LogH4 : Rat := ((35386098576105859132 : Rat) / 316972154173528905513)
def q11EdgeS004G021082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G021082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G021082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G021082P04LogP1 : Rat := ((500911003807942225 : Rat) / 86446951138235156049)
def q11EdgeS004G021082P04LogP2 : Rat := ((250911833735880310234373988937950625 : Rat) / 7473075361096416541999471565891381290401)
def q11EdgeS004G021082P04LogP3 : Rat := ((125684498503931308514848640060470144437880089902640625 : Rat) / 646024580593050965788917924900507424120145495813741220785649)
def q11EdgeS004G021082P04LogP4 : Rat := ((62956748308702044560550705334524336490613770070074101936436374937890625 : Rat) / 55846855352626336489827441417737074911525342362012531578334174500006951894740801)
def q11EdgeS004G021082P04LogP5 : Rat := ((31535727991795910076273864785774520012717805392287379691358662649224069011300463369140625 : Rat) / 4827790375892575396361857373352966711223250953274630148769159597052115349582072728502081848642255249)
def q11EdgeS004G021082P04LogP6 : Rat := ((15796593164184711328290517445453320975781862702391731811201961527617596754030222281144636234791347900390625 : Rat) / 417347758730427402536469590199811999866676132901483657216776756165408822248754437374281783524918950408228352120804351201)
theorem q11EdgeS004G021082P04LogH6_exact : hsum (q11EdgeS004G021082P04LogY ^ 2) 6 0 = q11EdgeS004G021082P04LogH6 := by
  have hBridge1 : q11EdgeS004G021082P04LogY = N3.frac (707750665) (9297685257) := rfl
  have hInt2 : (9297685257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (9297685257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (86446951138235156049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (707750665 : Int) * (707750665 : Int) * (86446951138235156049 : Int) = (500911003807942225 : Int) * 9297685257 * 9297685257 := rfl
  have hBridge6 : (q11EdgeS004G021082P04LogY * q11EdgeS004G021082P04LogY) = N3.frac (500911003807942225) (86446951138235156049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P04LogY ^ 2) = (q11EdgeS004G021082P04LogY * q11EdgeS004G021082P04LogY) := pow_two q11EdgeS004G021082P04LogY
  have hBridge8 : (q11EdgeS004G021082P04LogY ^ 2) = N3.frac (500911003807942225) (86446951138235156049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G021082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G021082P04LogH5_exact : hsum (q11EdgeS004G021082P04LogY ^ 2) 5 1 = q11EdgeS004G021082P04LogH5 := by
  have hBridge1 : q11EdgeS004G021082P04LogY = N3.frac (707750665) (9297685257) := rfl
  have hInt2 : (9297685257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (9297685257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (86446951138235156049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (707750665 : Int) * (707750665 : Int) * (86446951138235156049 : Int) = (500911003807942225 : Int) * 9297685257 * 9297685257 := rfl
  have hBridge6 : (q11EdgeS004G021082P04LogY * q11EdgeS004G021082P04LogY) = N3.frac (500911003807942225) (86446951138235156049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P04LogY ^ 2) = (q11EdgeS004G021082P04LogY * q11EdgeS004G021082P04LogY) := pow_two q11EdgeS004G021082P04LogY
  have hBridge8 : (q11EdgeS004G021082P04LogY ^ 2) = N3.frac (500911003807942225) (86446951138235156049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G021082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (86446951138235156049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (500911003807942225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 86446951138235156049 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G021082P04LogY ^ 2) * q11EdgeS004G021082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G021082P04LogY ^ 2) * q11EdgeS004G021082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G021082P04LogY ^ 2) * q11EdgeS004G021082P04LogH6)) = q11EdgeS004G021082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G021082P04LogY ^ 2) 5 0 q11EdgeS004G021082P04LogH6 q11EdgeS004G021082P04LogH5 q11EdgeS004G021082P04LogH6_exact hBridge32
theorem q11EdgeS004G021082P04LogH4_exact : hsum (q11EdgeS004G021082P04LogY ^ 2) 4 2 = q11EdgeS004G021082P04LogH4 := by
  have hBridge1 : q11EdgeS004G021082P04LogY = N3.frac (707750665) (9297685257) := rfl
  have hInt2 : (9297685257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (9297685257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (86446951138235156049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (707750665 : Int) * (707750665 : Int) * (86446951138235156049 : Int) = (500911003807942225 : Int) * 9297685257 * 9297685257 := rfl
  have hBridge6 : (q11EdgeS004G021082P04LogY * q11EdgeS004G021082P04LogY) = N3.frac (500911003807942225) (86446951138235156049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P04LogY ^ 2) = (q11EdgeS004G021082P04LogY * q11EdgeS004G021082P04LogY) := pow_two q11EdgeS004G021082P04LogY
  have hBridge8 : (q11EdgeS004G021082P04LogY ^ 2) = N3.frac (500911003807942225) (86446951138235156049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082P04LogH4 = N3.frac (35386098576105859132) (316972154173528905513) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G021082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (86446951138235156049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (950916462520586716539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (500911003807942225 : Int) * (1 : Int) * (950916462520586716539 : Int) = (500911003807942225 : Int) * 86446951138235156049 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G021082P04LogY ^ 2) * q11EdgeS004G021082P04LogH5) = N3.frac (500911003807942225) (950916462520586716539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (950916462520586716539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (316972154173528905513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 950916462520586716539 + (500911003807942225 : Int) * 9) * (316972154173528905513 : Int) = (35386098576105859132 : Int) * 9 * 950916462520586716539 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G021082P04LogY ^ 2) * q11EdgeS004G021082P04LogH5)) = N3.frac (35386098576105859132) (316972154173528905513) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (316972154173528905513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (316972154173528905513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (35386098576105859132 : Int) * 316972154173528905513 = (35386098576105859132 : Int) * 316972154173528905513 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G021082P04LogY ^ 2) * q11EdgeS004G021082P04LogH5)) = q11EdgeS004G021082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G021082P04LogY ^ 2) 4 1 q11EdgeS004G021082P04LogH5 q11EdgeS004G021082P04LogH4 q11EdgeS004G021082P04LogH5_exact hBridge32
theorem q11EdgeS004G021082P04LogH3_exact : hsum (q11EdgeS004G021082P04LogY ^ 2) 3 3 = q11EdgeS004G021082P04LogH3 := by
  have hBridge1 : q11EdgeS004G021082P04LogY = N3.frac (707750665) (9297685257) := rfl
  have hInt2 : (9297685257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (9297685257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (86446951138235156049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (707750665 : Int) * (707750665 : Int) * (86446951138235156049 : Int) = (500911003807942225 : Int) * 9297685257 * 9297685257 := rfl
  have hBridge6 : (q11EdgeS004G021082P04LogY * q11EdgeS004G021082P04LogY) = N3.frac (500911003807942225) (86446951138235156049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P04LogY ^ 2) = (q11EdgeS004G021082P04LogY * q11EdgeS004G021082P04LogY) := pow_two q11EdgeS004G021082P04LogY
  have hBridge8 : (q11EdgeS004G021082P04LogY ^ 2) = N3.frac (500911003807942225) (86446951138235156049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082P04LogH3 = N3.frac (3932193332447203121996977377858891991291) (27401276324020193987331395741601731398137) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G021082P04LogH4 = N3.frac (35386098576105859132) (316972154173528905513) := rfl
  have hInt19 : (86446951138235156049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (316972154173528905513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (27401276324020193987331395741601731398137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (500911003807942225 : Int) * (35386098576105859132 : Int) * (27401276324020193987331395741601731398137 : Int) = (17725286158603980949635129058644648700 : Int) * 86446951138235156049 * 316972154173528905513 := rfl
  have hBridge23 : ((q11EdgeS004G021082P04LogY ^ 2) * q11EdgeS004G021082P04LogH4) = N3.frac (17725286158603980949635129058644648700) (27401276324020193987331395741601731398137) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (27401276324020193987331395741601731398137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (27401276324020193987331395741601731398137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 27401276324020193987331395741601731398137 + (17725286158603980949635129058644648700 : Int) * 7) * (27401276324020193987331395741601731398137 : Int) = (3932193332447203121996977377858891991291 : Int) * 7 * 27401276324020193987331395741601731398137 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G021082P04LogY ^ 2) * q11EdgeS004G021082P04LogH4)) = N3.frac (3932193332447203121996977377858891991291) (27401276324020193987331395741601731398137) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (27401276324020193987331395741601731398137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (27401276324020193987331395741601731398137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3932193332447203121996977377858891991291 : Int) * 27401276324020193987331395741601731398137 = (3932193332447203121996977377858891991291 : Int) * 27401276324020193987331395741601731398137 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G021082P04LogY ^ 2) * q11EdgeS004G021082P04LogH4)) = q11EdgeS004G021082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G021082P04LogY ^ 2) 3 2 q11EdgeS004G021082P04LogH4 q11EdgeS004G021082P04LogH3 q11EdgeS004G021082P04LogH4_exact hBridge32
theorem q11EdgeS004G021082P04LogH2_exact : hsum (q11EdgeS004G021082P04LogY ^ 2) 2 4 = q11EdgeS004G021082P04LogH2 := by
  have hBridge1 : q11EdgeS004G021082P04LogY = N3.frac (707750665) (9297685257) := rfl
  have hInt2 : (9297685257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (9297685257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (86446951138235156049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (707750665 : Int) * (707750665 : Int) * (86446951138235156049 : Int) = (500911003807942225 : Int) * 9297685257 * 9297685257 := rfl
  have hBridge6 : (q11EdgeS004G021082P04LogY * q11EdgeS004G021082P04LogY) = N3.frac (500911003807942225) (86446951138235156049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P04LogY ^ 2) = (q11EdgeS004G021082P04LogY * q11EdgeS004G021082P04LogY) := pow_two q11EdgeS004G021082P04LogY
  have hBridge8 : (q11EdgeS004G021082P04LogY ^ 2) = N3.frac (500911003807942225) (86446951138235156049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082P04LogH2 = N3.frac (2378605190054468671178691367735484514736041256348807798693088) (11843783977539267706130161956509302775536000756585255714403565) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G021082P04LogH3 = N3.frac (3932193332447203121996977377858891991291) (27401276324020193987331395741601731398137) := rfl
  have hInt19 : (86446951138235156049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (27401276324020193987331395741601731398137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2368756795507853541226032391301860555107200151317051142880713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (500911003807942225 : Int) * (3932193332447203121996977377858891991291 : Int) * (2368756795507853541226032391301860555107200151317051142880713 : Int) = (1969678909323025990531795286724791925768221006351331162475 : Int) * 86446951138235156049 * 27401276324020193987331395741601731398137 := rfl
  have hBridge23 : ((q11EdgeS004G021082P04LogY ^ 2) * q11EdgeS004G021082P04LogH3) = N3.frac (1969678909323025990531795286724791925768221006351331162475) (2368756795507853541226032391301860555107200151317051142880713) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2368756795507853541226032391301860555107200151317051142880713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11843783977539267706130161956509302775536000756585255714403565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2368756795507853541226032391301860555107200151317051142880713 + (1969678909323025990531795286724791925768221006351331162475 : Int) * 5) * (11843783977539267706130161956509302775536000756585255714403565 : Int) = (2378605190054468671178691367735484514736041256348807798693088 : Int) * 5 * 2368756795507853541226032391301860555107200151317051142880713 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G021082P04LogY ^ 2) * q11EdgeS004G021082P04LogH3)) = N3.frac (2378605190054468671178691367735484514736041256348807798693088) (11843783977539267706130161956509302775536000756585255714403565) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11843783977539267706130161956509302775536000756585255714403565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11843783977539267706130161956509302775536000756585255714403565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2378605190054468671178691367735484514736041256348807798693088 : Int) * 11843783977539267706130161956509302775536000756585255714403565 = (2378605190054468671178691367735484514736041256348807798693088 : Int) * 11843783977539267706130161956509302775536000756585255714403565 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G021082P04LogY ^ 2) * q11EdgeS004G021082P04LogH3)) = q11EdgeS004G021082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G021082P04LogY ^ 2) 2 3 q11EdgeS004G021082P04LogH3 q11EdgeS004G021082P04LogH2 q11EdgeS004G021082P04LogH3_exact hBridge32
theorem q11EdgeS004G021082P04LogH1_exact : hsum (q11EdgeS004G021082P04LogY ^ 2) 1 5 = q11EdgeS004G021082P04LogH1 := by
  have hBridge1 : q11EdgeS004G021082P04LogY = N3.frac (707750665) (9297685257) := rfl
  have hInt2 : (9297685257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (9297685257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (86446951138235156049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (707750665 : Int) * (707750665 : Int) * (86446951138235156049 : Int) = (500911003807942225 : Int) * 9297685257 * 9297685257 := rfl
  have hBridge6 : (q11EdgeS004G021082P04LogY * q11EdgeS004G021082P04LogY) = N3.frac (500911003807942225) (86446951138235156049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P04LogY ^ 2) = (q11EdgeS004G021082P04LogY * q11EdgeS004G021082P04LogY) := pow_two q11EdgeS004G021082P04LogY
  have hBridge8 : (q11EdgeS004G021082P04LogY ^ 2) = N3.frac (500911003807942225) (86446951138235156049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082P04LogH1 = N3.frac (68495561555892559840172476332159148402282864964377616263159423311874860904629139) (204771802959629900462700618531702608008926255327379282453891973166692156947382937) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G021082P04LogH2 = N3.frac (2378605190054468671178691367735484514736041256348807798693088) (11843783977539267706130161956509302775536000756585255714403565) := rfl
  have hInt19 : (86446951138235156049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11843783977539267706130161956509302775536000756585255714403565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (204771802959629900462700618531702608008926255327379282453891973166692156947382937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (500911003807942225 : Int) * (2378605190054468671178691367735484514736041256348807798693088 : Int) * (204771802959629900462700618531702608008926255327379282453891973166692156947382937 : Int) = (238293902682593019272270154924945732640779855251188778528765589644141922168160 : Int) * 86446951138235156049 * 11843783977539267706130161956509302775536000756585255714403565 := rfl
  have hBridge23 : ((q11EdgeS004G021082P04LogY ^ 2) * q11EdgeS004G021082P04LogH2) = N3.frac (238293902682593019272270154924945732640779855251188778528765589644141922168160) (204771802959629900462700618531702608008926255327379282453891973166692156947382937) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (204771802959629900462700618531702608008926255327379282453891973166692156947382937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (204771802959629900462700618531702608008926255327379282453891973166692156947382937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 204771802959629900462700618531702608008926255327379282453891973166692156947382937 + (238293902682593019272270154924945732640779855251188778528765589644141922168160 : Int) * 3) * (204771802959629900462700618531702608008926255327379282453891973166692156947382937 : Int) = (68495561555892559840172476332159148402282864964377616263159423311874860904629139 : Int) * 3 * 204771802959629900462700618531702608008926255327379282453891973166692156947382937 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G021082P04LogY ^ 2) * q11EdgeS004G021082P04LogH2)) = N3.frac (68495561555892559840172476332159148402282864964377616263159423311874860904629139) (204771802959629900462700618531702608008926255327379282453891973166692156947382937) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (204771802959629900462700618531702608008926255327379282453891973166692156947382937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (204771802959629900462700618531702608008926255327379282453891973166692156947382937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (68495561555892559840172476332159148402282864964377616263159423311874860904629139 : Int) * 204771802959629900462700618531702608008926255327379282453891973166692156947382937 = (68495561555892559840172476332159148402282864964377616263159423311874860904629139 : Int) * 204771802959629900462700618531702608008926255327379282453891973166692156947382937 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G021082P04LogY ^ 2) * q11EdgeS004G021082P04LogH2)) = q11EdgeS004G021082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G021082P04LogY ^ 2) 1 4 q11EdgeS004G021082P04LogH2 q11EdgeS004G021082P04LogH1 q11EdgeS004G021082P04LogH2_exact hBridge32
theorem q11EdgeS004G021082P04LogH0_exact : hsum (q11EdgeS004G021082P04LogY ^ 2) 0 6 = q11EdgeS004G021082P04LogH0 := by
  have hBridge1 : q11EdgeS004G021082P04LogY = N3.frac (707750665) (9297685257) := rfl
  have hInt2 : (9297685257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (9297685257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (86446951138235156049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (707750665 : Int) * (707750665 : Int) * (86446951138235156049 : Int) = (500911003807942225 : Int) * 9297685257 * 9297685257 := rfl
  have hBridge6 : (q11EdgeS004G021082P04LogY * q11EdgeS004G021082P04LogY) = N3.frac (500911003807942225) (86446951138235156049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P04LogY ^ 2) = (q11EdgeS004G021082P04LogY * q11EdgeS004G021082P04LogY) := pow_two q11EdgeS004G021082P04LogY
  have hBridge8 : (q11EdgeS004G021082P04LogY ^ 2) = N3.frac (500911003807942225) (86446951138235156049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082P04LogH0 = N3.frac (17736208225434793959109347647098294802911964687466909442852073951561662310187469651241334774718430188) (17701898044939443119993477035627544607818586828673643878820251855857756281800933337840966778354935913) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G021082P04LogH1 = N3.frac (68495561555892559840172476332159148402282864964377616263159423311874860904629139) (204771802959629900462700618531702608008926255327379282453891973166692156947382937) := rfl
  have hInt19 : (86446951138235156049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (204771802959629900462700618531702608008926255327379282453891973166692156947382937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17701898044939443119993477035627544607818586828673643878820251855857756281800933337840966778354935913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (500911003807942225 : Int) * (68495561555892559840172476332159148402282864964377616263159423311874860904629139 : Int) * (17701898044939443119993477035627544607818586828673643878820251855857756281800933337840966778354935913 : Int) = (34310180495350839115870611470750195093377858793265564031822095703906028386536313400367996363494275 : Int) * 86446951138235156049 * 204771802959629900462700618531702608008926255327379282453891973166692156947382937 := rfl
  have hBridge23 : ((q11EdgeS004G021082P04LogY ^ 2) * q11EdgeS004G021082P04LogH1) = N3.frac (34310180495350839115870611470750195093377858793265564031822095703906028386536313400367996363494275) (17701898044939443119993477035627544607818586828673643878820251855857756281800933337840966778354935913) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17701898044939443119993477035627544607818586828673643878820251855857756281800933337840966778354935913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17701898044939443119993477035627544607818586828673643878820251855857756281800933337840966778354935913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17701898044939443119993477035627544607818586828673643878820251855857756281800933337840966778354935913 + (34310180495350839115870611470750195093377858793265564031822095703906028386536313400367996363494275 : Int) * 1) * (17701898044939443119993477035627544607818586828673643878820251855857756281800933337840966778354935913 : Int) = (17736208225434793959109347647098294802911964687466909442852073951561662310187469651241334774718430188 : Int) * 1 * 17701898044939443119993477035627544607818586828673643878820251855857756281800933337840966778354935913 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G021082P04LogY ^ 2) * q11EdgeS004G021082P04LogH1)) = N3.frac (17736208225434793959109347647098294802911964687466909442852073951561662310187469651241334774718430188) (17701898044939443119993477035627544607818586828673643878820251855857756281800933337840966778354935913) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17701898044939443119993477035627544607818586828673643878820251855857756281800933337840966778354935913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17701898044939443119993477035627544607818586828673643878820251855857756281800933337840966778354935913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17736208225434793959109347647098294802911964687466909442852073951561662310187469651241334774718430188 : Int) * 17701898044939443119993477035627544607818586828673643878820251855857756281800933337840966778354935913 = (17736208225434793959109347647098294802911964687466909442852073951561662310187469651241334774718430188 : Int) * 17701898044939443119993477035627544607818586828673643878820251855857756281800933337840966778354935913 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G021082P04LogY ^ 2) * q11EdgeS004G021082P04LogH1)) = q11EdgeS004G021082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G021082P04LogY ^ 2) 0 5 q11EdgeS004G021082P04LogH1 q11EdgeS004G021082P04LogH0 q11EdgeS004G021082P04LogH1_exact hBridge32
theorem q11EdgeS004G021082P04LogP0_exact : (q11EdgeS004G021082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G021082P04LogP0 := by
  have hBridge1 : q11EdgeS004G021082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G021082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G021082P04LogP1_exact : (q11EdgeS004G021082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G021082P04LogP1 := by
  have hBridge1 : q11EdgeS004G021082P04LogP1 = N3.frac (500911003807942225) (86446951138235156049) := rfl
  have hBridge2 : q11EdgeS004G021082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G021082P04LogY = N3.frac (707750665) (9297685257) := rfl
  have hInt4 : (9297685257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9297685257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (86446951138235156049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (707750665 : Int) * (707750665 : Int) * (86446951138235156049 : Int) = (500911003807942225 : Int) * 9297685257 * 9297685257 := rfl
  have hBridge8 : (q11EdgeS004G021082P04LogY * q11EdgeS004G021082P04LogY) = N3.frac (500911003807942225) (86446951138235156049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082P04LogY ^ 2) = (q11EdgeS004G021082P04LogY * q11EdgeS004G021082P04LogY) := pow_two q11EdgeS004G021082P04LogY
  have hBridge10 : (q11EdgeS004G021082P04LogY ^ 2) = N3.frac (500911003807942225) (86446951138235156049) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (86446951138235156049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (86446951138235156049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (500911003807942225 : Int) * (86446951138235156049 : Int) = (500911003807942225 : Int) * 1 * 86446951138235156049 := rfl
  have hBridge15 : (q11EdgeS004G021082P04LogP0 * (q11EdgeS004G021082P04LogY ^ 2)) = N3.frac (500911003807942225) (86446951138235156049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (86446951138235156049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (86446951138235156049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (500911003807942225 : Int) * 86446951138235156049 = (500911003807942225 : Int) * 86446951138235156049 := rfl
  have hBridge19 : (q11EdgeS004G021082P04LogP0 * (q11EdgeS004G021082P04LogY ^ 2)) = q11EdgeS004G021082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082P04LogY ^ 2) 0 q11EdgeS004G021082P04LogP0 q11EdgeS004G021082P04LogP1 q11EdgeS004G021082P04LogP0_exact hBridge19
theorem q11EdgeS004G021082P04LogP2_exact : (q11EdgeS004G021082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G021082P04LogP2 := by
  have hBridge1 : q11EdgeS004G021082P04LogP2 = N3.frac (250911833735880310234373988937950625) (7473075361096416541999471565891381290401) := rfl
  have hBridge2 : q11EdgeS004G021082P04LogP1 = N3.frac (500911003807942225) (86446951138235156049) := rfl
  have hBridge3 : q11EdgeS004G021082P04LogY = N3.frac (707750665) (9297685257) := rfl
  have hInt4 : (9297685257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9297685257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (86446951138235156049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (707750665 : Int) * (707750665 : Int) * (86446951138235156049 : Int) = (500911003807942225 : Int) * 9297685257 * 9297685257 := rfl
  have hBridge8 : (q11EdgeS004G021082P04LogY * q11EdgeS004G021082P04LogY) = N3.frac (500911003807942225) (86446951138235156049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082P04LogY ^ 2) = (q11EdgeS004G021082P04LogY * q11EdgeS004G021082P04LogY) := pow_two q11EdgeS004G021082P04LogY
  have hBridge10 : (q11EdgeS004G021082P04LogY ^ 2) = N3.frac (500911003807942225) (86446951138235156049) := hBridge9.trans hBridge8
  have hInt11 : (86446951138235156049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (86446951138235156049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7473075361096416541999471565891381290401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (500911003807942225 : Int) * (500911003807942225 : Int) * (7473075361096416541999471565891381290401 : Int) = (250911833735880310234373988937950625 : Int) * 86446951138235156049 * 86446951138235156049 := rfl
  have hBridge15 : (q11EdgeS004G021082P04LogP1 * (q11EdgeS004G021082P04LogY ^ 2)) = N3.frac (250911833735880310234373988937950625) (7473075361096416541999471565891381290401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7473075361096416541999471565891381290401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7473075361096416541999471565891381290401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (250911833735880310234373988937950625 : Int) * 7473075361096416541999471565891381290401 = (250911833735880310234373988937950625 : Int) * 7473075361096416541999471565891381290401 := rfl
  have hBridge19 : (q11EdgeS004G021082P04LogP1 * (q11EdgeS004G021082P04LogY ^ 2)) = q11EdgeS004G021082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082P04LogY ^ 2) 1 q11EdgeS004G021082P04LogP1 q11EdgeS004G021082P04LogP2 q11EdgeS004G021082P04LogP1_exact hBridge19
theorem q11EdgeS004G021082P04LogP3_exact : (q11EdgeS004G021082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G021082P04LogP3 := by
  have hBridge1 : q11EdgeS004G021082P04LogP3 = N3.frac (125684498503931308514848640060470144437880089902640625) (646024580593050965788917924900507424120145495813741220785649) := rfl
  have hBridge2 : q11EdgeS004G021082P04LogP2 = N3.frac (250911833735880310234373988937950625) (7473075361096416541999471565891381290401) := rfl
  have hBridge3 : q11EdgeS004G021082P04LogY = N3.frac (707750665) (9297685257) := rfl
  have hInt4 : (9297685257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9297685257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (86446951138235156049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (707750665 : Int) * (707750665 : Int) * (86446951138235156049 : Int) = (500911003807942225 : Int) * 9297685257 * 9297685257 := rfl
  have hBridge8 : (q11EdgeS004G021082P04LogY * q11EdgeS004G021082P04LogY) = N3.frac (500911003807942225) (86446951138235156049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082P04LogY ^ 2) = (q11EdgeS004G021082P04LogY * q11EdgeS004G021082P04LogY) := pow_two q11EdgeS004G021082P04LogY
  have hBridge10 : (q11EdgeS004G021082P04LogY ^ 2) = N3.frac (500911003807942225) (86446951138235156049) := hBridge9.trans hBridge8
  have hInt11 : (7473075361096416541999471565891381290401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (86446951138235156049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (646024580593050965788917924900507424120145495813741220785649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (250911833735880310234373988937950625 : Int) * (500911003807942225 : Int) * (646024580593050965788917924900507424120145495813741220785649 : Int) = (125684498503931308514848640060470144437880089902640625 : Int) * 7473075361096416541999471565891381290401 * 86446951138235156049 := rfl
  have hBridge15 : (q11EdgeS004G021082P04LogP2 * (q11EdgeS004G021082P04LogY ^ 2)) = N3.frac (125684498503931308514848640060470144437880089902640625) (646024580593050965788917924900507424120145495813741220785649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (646024580593050965788917924900507424120145495813741220785649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (646024580593050965788917924900507424120145495813741220785649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (125684498503931308514848640060470144437880089902640625 : Int) * 646024580593050965788917924900507424120145495813741220785649 = (125684498503931308514848640060470144437880089902640625 : Int) * 646024580593050965788917924900507424120145495813741220785649 := rfl
  have hBridge19 : (q11EdgeS004G021082P04LogP2 * (q11EdgeS004G021082P04LogY ^ 2)) = q11EdgeS004G021082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082P04LogY ^ 2) 2 q11EdgeS004G021082P04LogP2 q11EdgeS004G021082P04LogP3 q11EdgeS004G021082P04LogP2_exact hBridge19
theorem q11EdgeS004G021082P04LogP4_exact : (q11EdgeS004G021082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G021082P04LogP4 := by
  have hBridge1 : q11EdgeS004G021082P04LogP4 = N3.frac (62956748308702044560550705334524336490613770070074101936436374937890625) (55846855352626336489827441417737074911525342362012531578334174500006951894740801) := rfl
  have hBridge2 : q11EdgeS004G021082P04LogP3 = N3.frac (125684498503931308514848640060470144437880089902640625) (646024580593050965788917924900507424120145495813741220785649) := rfl
  have hBridge3 : q11EdgeS004G021082P04LogY = N3.frac (707750665) (9297685257) := rfl
  have hInt4 : (9297685257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9297685257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (86446951138235156049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (707750665 : Int) * (707750665 : Int) * (86446951138235156049 : Int) = (500911003807942225 : Int) * 9297685257 * 9297685257 := rfl
  have hBridge8 : (q11EdgeS004G021082P04LogY * q11EdgeS004G021082P04LogY) = N3.frac (500911003807942225) (86446951138235156049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082P04LogY ^ 2) = (q11EdgeS004G021082P04LogY * q11EdgeS004G021082P04LogY) := pow_two q11EdgeS004G021082P04LogY
  have hBridge10 : (q11EdgeS004G021082P04LogY ^ 2) = N3.frac (500911003807942225) (86446951138235156049) := hBridge9.trans hBridge8
  have hInt11 : (646024580593050965788917924900507424120145495813741220785649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (86446951138235156049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (55846855352626336489827441417737074911525342362012531578334174500006951894740801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (125684498503931308514848640060470144437880089902640625 : Int) * (500911003807942225 : Int) * (55846855352626336489827441417737074911525342362012531578334174500006951894740801 : Int) = (62956748308702044560550705334524336490613770070074101936436374937890625 : Int) * 646024580593050965788917924900507424120145495813741220785649 * 86446951138235156049 := rfl
  have hBridge15 : (q11EdgeS004G021082P04LogP3 * (q11EdgeS004G021082P04LogY ^ 2)) = N3.frac (62956748308702044560550705334524336490613770070074101936436374937890625) (55846855352626336489827441417737074911525342362012531578334174500006951894740801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (55846855352626336489827441417737074911525342362012531578334174500006951894740801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (55846855352626336489827441417737074911525342362012531578334174500006951894740801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62956748308702044560550705334524336490613770070074101936436374937890625 : Int) * 55846855352626336489827441417737074911525342362012531578334174500006951894740801 = (62956748308702044560550705334524336490613770070074101936436374937890625 : Int) * 55846855352626336489827441417737074911525342362012531578334174500006951894740801 := rfl
  have hBridge19 : (q11EdgeS004G021082P04LogP3 * (q11EdgeS004G021082P04LogY ^ 2)) = q11EdgeS004G021082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082P04LogY ^ 2) 3 q11EdgeS004G021082P04LogP3 q11EdgeS004G021082P04LogP4 q11EdgeS004G021082P04LogP3_exact hBridge19
theorem q11EdgeS004G021082P04LogP5_exact : (q11EdgeS004G021082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G021082P04LogP5 := by
  have hBridge1 : q11EdgeS004G021082P04LogP5 = N3.frac (31535727991795910076273864785774520012717805392287379691358662649224069011300463369140625) (4827790375892575396361857373352966711223250953274630148769159597052115349582072728502081848642255249) := rfl
  have hBridge2 : q11EdgeS004G021082P04LogP4 = N3.frac (62956748308702044560550705334524336490613770070074101936436374937890625) (55846855352626336489827441417737074911525342362012531578334174500006951894740801) := rfl
  have hBridge3 : q11EdgeS004G021082P04LogY = N3.frac (707750665) (9297685257) := rfl
  have hInt4 : (9297685257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9297685257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (86446951138235156049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (707750665 : Int) * (707750665 : Int) * (86446951138235156049 : Int) = (500911003807942225 : Int) * 9297685257 * 9297685257 := rfl
  have hBridge8 : (q11EdgeS004G021082P04LogY * q11EdgeS004G021082P04LogY) = N3.frac (500911003807942225) (86446951138235156049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082P04LogY ^ 2) = (q11EdgeS004G021082P04LogY * q11EdgeS004G021082P04LogY) := pow_two q11EdgeS004G021082P04LogY
  have hBridge10 : (q11EdgeS004G021082P04LogY ^ 2) = N3.frac (500911003807942225) (86446951138235156049) := hBridge9.trans hBridge8
  have hInt11 : (55846855352626336489827441417737074911525342362012531578334174500006951894740801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (86446951138235156049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4827790375892575396361857373352966711223250953274630148769159597052115349582072728502081848642255249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (62956748308702044560550705334524336490613770070074101936436374937890625 : Int) * (500911003807942225 : Int) * (4827790375892575396361857373352966711223250953274630148769159597052115349582072728502081848642255249 : Int) = (31535727991795910076273864785774520012717805392287379691358662649224069011300463369140625 : Int) * 55846855352626336489827441417737074911525342362012531578334174500006951894740801 * 86446951138235156049 := rfl
  have hBridge15 : (q11EdgeS004G021082P04LogP4 * (q11EdgeS004G021082P04LogY ^ 2)) = N3.frac (31535727991795910076273864785774520012717805392287379691358662649224069011300463369140625) (4827790375892575396361857373352966711223250953274630148769159597052115349582072728502081848642255249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4827790375892575396361857373352966711223250953274630148769159597052115349582072728502081848642255249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4827790375892575396361857373352966711223250953274630148769159597052115349582072728502081848642255249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31535727991795910076273864785774520012717805392287379691358662649224069011300463369140625 : Int) * 4827790375892575396361857373352966711223250953274630148769159597052115349582072728502081848642255249 = (31535727991795910076273864785774520012717805392287379691358662649224069011300463369140625 : Int) * 4827790375892575396361857373352966711223250953274630148769159597052115349582072728502081848642255249 := rfl
  have hBridge19 : (q11EdgeS004G021082P04LogP4 * (q11EdgeS004G021082P04LogY ^ 2)) = q11EdgeS004G021082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082P04LogY ^ 2) 4 q11EdgeS004G021082P04LogP4 q11EdgeS004G021082P04LogP5 q11EdgeS004G021082P04LogP4_exact hBridge19
theorem q11EdgeS004G021082P04LogP6_exact : (q11EdgeS004G021082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G021082P04LogP6 := by
  have hBridge1 : q11EdgeS004G021082P04LogP6 = N3.frac (15796593164184711328290517445453320975781862702391731811201961527617596754030222281144636234791347900390625) (417347758730427402536469590199811999866676132901483657216776756165408822248754437374281783524918950408228352120804351201) := rfl
  have hBridge2 : q11EdgeS004G021082P04LogP5 = N3.frac (31535727991795910076273864785774520012717805392287379691358662649224069011300463369140625) (4827790375892575396361857373352966711223250953274630148769159597052115349582072728502081848642255249) := rfl
  have hBridge3 : q11EdgeS004G021082P04LogY = N3.frac (707750665) (9297685257) := rfl
  have hInt4 : (9297685257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9297685257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (86446951138235156049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (707750665 : Int) * (707750665 : Int) * (86446951138235156049 : Int) = (500911003807942225 : Int) * 9297685257 * 9297685257 := rfl
  have hBridge8 : (q11EdgeS004G021082P04LogY * q11EdgeS004G021082P04LogY) = N3.frac (500911003807942225) (86446951138235156049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082P04LogY ^ 2) = (q11EdgeS004G021082P04LogY * q11EdgeS004G021082P04LogY) := pow_two q11EdgeS004G021082P04LogY
  have hBridge10 : (q11EdgeS004G021082P04LogY ^ 2) = N3.frac (500911003807942225) (86446951138235156049) := hBridge9.trans hBridge8
  have hInt11 : (4827790375892575396361857373352966711223250953274630148769159597052115349582072728502081848642255249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (86446951138235156049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (417347758730427402536469590199811999866676132901483657216776756165408822248754437374281783524918950408228352120804351201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31535727991795910076273864785774520012717805392287379691358662649224069011300463369140625 : Int) * (500911003807942225 : Int) * (417347758730427402536469590199811999866676132901483657216776756165408822248754437374281783524918950408228352120804351201 : Int) = (15796593164184711328290517445453320975781862702391731811201961527617596754030222281144636234791347900390625 : Int) * 4827790375892575396361857373352966711223250953274630148769159597052115349582072728502081848642255249 * 86446951138235156049 := rfl
  have hBridge15 : (q11EdgeS004G021082P04LogP5 * (q11EdgeS004G021082P04LogY ^ 2)) = N3.frac (15796593164184711328290517445453320975781862702391731811201961527617596754030222281144636234791347900390625) (417347758730427402536469590199811999866676132901483657216776756165408822248754437374281783524918950408228352120804351201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (417347758730427402536469590199811999866676132901483657216776756165408822248754437374281783524918950408228352120804351201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (417347758730427402536469590199811999866676132901483657216776756165408822248754437374281783524918950408228352120804351201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15796593164184711328290517445453320975781862702391731811201961527617596754030222281144636234791347900390625 : Int) * 417347758730427402536469590199811999866676132901483657216776756165408822248754437374281783524918950408228352120804351201 = (15796593164184711328290517445453320975781862702391731811201961527617596754030222281144636234791347900390625 : Int) * 417347758730427402536469590199811999866676132901483657216776756165408822248754437374281783524918950408228352120804351201 := rfl
  have hBridge19 : (q11EdgeS004G021082P04LogP5 * (q11EdgeS004G021082P04LogY ^ 2)) = q11EdgeS004G021082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082P04LogY ^ 2) 5 q11EdgeS004G021082P04LogP5 q11EdgeS004G021082P04LogP6 q11EdgeS004G021082P04LogP5_exact hBridge19
def q11EdgeS004G021082P04LogPositive : QI := ⟨((929840047315 : Rat) / 1099511627776), ((929840047317 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G021082P04LogPositive_exact : logPos q11EdgeS004G021082P04LogArgument q11EdgeS004G021082P04LogK = q11EdgeS004G021082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G021082P04LogArgument q11EdgeS004G021082P04LogK q11EdgeS004G021082P04LogDown q11EdgeS004G021082P04LogUp q11EdgeS004G021082P04LogY q11EdgeS004G021082P04LogH0 q11EdgeS004G021082P04LogP6 q11EdgeS004G021082P04LogPositive
    q11EdgeS004G021082P04LogDown_exact q11EdgeS004G021082P04LogUp_exact q11EdgeS004G021082P04LogY_exact q11EdgeS004G021082P04LogH0_exact q11EdgeS004G021082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G021082P04LogDown = N3.frac (5002717961) (4294967296) := rfl
  have hBridge5 : q11EdgeS004G021082P04LogUp = N3.frac (1280695798017) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G021082P04LogY = N3.frac (707750665) (9297685257) := rfl
  have hBridge7 : q11EdgeS004G021082P04LogH0 = N3.frac (17736208225434793959109347647098294802911964687466909442852073951561662310187469651241334774718430188) (17701898044939443119993477035627544607818586828673643878820251855857756281800933337840966778354935913) := rfl
  have hBridge8 : q11EdgeS004G021082P04LogP6 = N3.frac (15796593164184711328290517445453320975781862702391731811201961527617596754030222281144636234791347900390625) (417347758730427402536469590199811999866676132901483657216776756165408822248754437374281783524918950408228352120804351201) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (4294967296 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4294967295 rfl
  have hInt11 : (0 : Int) * 4294967296 < (5002717961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5002717960 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G021082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (9297685257 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9297685256 rfl
  have hInt15 : (0 : Int) * 9297685257 ≤ (707750665 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 707750665 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G021082P04LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (9297685257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17701898044939443119993477035627544607818586828673643878820251855857756281800933337840966778354935913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (164586676473350583754553433370322285243224721687533323556575350233235549670399675304083757025737474351479934641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (707750665 : Int) * (17736208225434793959109347647098294802911964687466909442852073951561662310187469651241334774718430188 : Int) * (164586676473350583754553433370322285243224721687533323556575350233235549670399675304083757025737474351479934641 : Int) = (12552813166129945338697623604950003467126986944011222323673334835846944288540617920333372762294594153313075020 : Int) * 9297685257 * 17701898044939443119993477035627544607818586828673643878820251855857756281800933337840966778354935913 := rfl
  have hBridge21 : (q11EdgeS004G021082P04LogY * q11EdgeS004G021082P04LogH0) = N3.frac (12552813166129945338697623604950003467126986944011222323673334835846944288540617920333372762294594153313075020) (164586676473350583754553433370322285243224721687533323556575350233235549670399675304083757025737474351479934641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (164586676473350583754553433370322285243224721687533323556575350233235549670399675304083757025737474351479934641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (164586676473350583754553433370322285243224721687533323556575350233235549670399675304083757025737474351479934641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (12552813166129945338697623604950003467126986944011222323673334835846944288540617920333372762294594153313075020 : Int) * (164586676473350583754553433370322285243224721687533323556575350233235549670399675304083757025737474351479934641 : Int) = (25105626332259890677395247209900006934253973888022444647346669671693888577081235840666745524589188306626150040 : Int) * 1 * 164586676473350583754553433370322285243224721687533323556575350233235549670399675304083757025737474351479934641 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G021082P04LogY * q11EdgeS004G021082P04LogH0)) = N3.frac (25105626332259890677395247209900006934253973888022444647346669671693888577081235840666745524589188306626150040) (164586676473350583754553433370322285243224721687533323556575350233235549670399675304083757025737474351479934641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (9297685257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (417347758730427402536469590199811999866676132901483657216776756165408822248754437374281783524918950408228352120804351201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3880368103389887897872137713629623715332080646471897233130866898859405459999977718988189529643304417330498881003007299142987943657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (707750665 : Int) * (15796593164184711328290517445453320975781862702391731811201961527617596754030222281144636234791347900390625 : Int) * (3880368103389887897872137713629623715332080646471897233130866898859405459999977718988189529643304417330498881003007299142987943657 : Int) = (11180049316686183625430647035213689147068062222556445279879842720475769968366731249577933256356672612747818603515625 : Int) * 9297685257 * 417347758730427402536469590199811999866676132901483657216776756165408822248754437374281783524918950408228352120804351201 := rfl
  have hBridge31 : (q11EdgeS004G021082P04LogY * q11EdgeS004G021082P04LogP6) = N3.frac (11180049316686183625430647035213689147068062222556445279879842720475769968366731249577933256356672612747818603515625) (3880368103389887897872137713629623715332080646471897233130866898859405459999977718988189529643304417330498881003007299142987943657) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (9297685257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (9297685257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (86446951138235156049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (707750665 : Int) * (707750665 : Int) * (86446951138235156049 : Int) = (500911003807942225 : Int) * 9297685257 * 9297685257 := rfl
  have hBridge36 : (q11EdgeS004G021082P04LogY * q11EdgeS004G021082P04LogY) = N3.frac (500911003807942225) (86446951138235156049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G021082P04LogY ^ 2) = (q11EdgeS004G021082P04LogY * q11EdgeS004G021082P04LogY) := pow_two q11EdgeS004G021082P04LogY
  have hBridge38 : (q11EdgeS004G021082P04LogY ^ 2) = N3.frac (500911003807942225) (86446951138235156049) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (86446951138235156049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (86446951138235156049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 86446951138235156049 - (500911003807942225 : Int) * 1) * (86446951138235156049 : Int) = (85946040134427213824 : Int) * 1 * 86446951138235156049 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G021082P04LogY ^ 2)) = N3.frac (85946040134427213824) (86446951138235156049) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (3880368103389887897872137713629623715332080646471897233130866898859405459999977718988189529643304417330498881003007299142987943657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (86446951138235156049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3857883573210157242615493289092262471375796129089698919263445322279491631372272949974395805543605479876911524851512875863068639232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (85946040134427213824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (11180049316686183625430647035213689147068062222556445279879842720475769968366731249577933256356672612747818603515625 : Int) * 86446951138235156049 * (3857883573210157242615493289092262471375796129089698919263445322279491631372272949974395805543605479876911524851512875863068639232 : Int) = (11180049316686183625430647035213689147068062222556445279879842720475769968366731249577933256356672612747818603515625 : Int) * 3880368103389887897872137713629623715332080646471897233130866898859405459999977718988189529643304417330498881003007299142987943657 * (85946040134427213824 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G021082P04LogY * q11EdgeS004G021082P04LogP6) / ((1 : Rat) - (q11EdgeS004G021082P04LogY ^ 2))) = N3.frac (11180049316686183625430647035213689147068062222556445279879842720475769968366731249577933256356672612747818603515625) (3857883573210157242615493289092262471375796129089698919263445322279491631372272949974395805543605479876911524851512875863068639232) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (3857883573210157242615493289092262471375796129089698919263445322279491631372272949974395805543605479876911524851512875863068639232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1928941786605078621307746644546131235687898064544849459631722661139745815686136474987197902771802739938455762425756437931534319616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (11180049316686183625430647035213689147068062222556445279879842720475769968366731249577933256356672612747818603515625 : Int) * (1928941786605078621307746644546131235687898064544849459631722661139745815686136474987197902771802739938455762425756437931534319616 : Int) = (11180049316686183625430647035213689147068062222556445279879842720475769968366731249577933256356672612747818603515625 : Int) * 1 * 3857883573210157242615493289092262471375796129089698919263445322279491631372272949974395805543605479876911524851512875863068639232 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G021082P04LogY * q11EdgeS004G021082P04LogP6) / ((1 : Rat) - (q11EdgeS004G021082P04LogY ^ 2)))) = N3.frac (11180049316686183625430647035213689147068062222556445279879842720475769968366731249577933256356672612747818603515625) (1928941786605078621307746644546131235687898064544849459631722661139745815686136474987197902771802739938455762425756437931534319616) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS004G021082P04LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G021082P04LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS004G021082P04LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G021082P04LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1280695798017 : Int) * 4294967296 - (5002717961 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 4294967296 := rfl
  have hBridge70 : (q11EdgeS004G021082P04LogUp - q11EdgeS004G021082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1280695798016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (5002717961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 4294967296 * (1280695798016 : Int) = (1 : Int) * 1099511627776 * (5002717961 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G021082P04LogUp - q11EdgeS004G021082P04LogDown) / q11EdgeS004G021082P04LogDown) = N3.frac (1) (1280695798016) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (164586676473350583754553433370322285243224721687533323556575350233235549670399675304083757025737474351479934641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (1928941786605078621307746644546131235687898064544849459631722661139745815686136474987197902771802739938455762425756437931534319616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (21218359652655864834385213090007443592566878709993344055948949272537203972547501224859176930489830139323013386683320817246877515776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((25105626332259890677395247209900006934253973888022444647346669671693888577081235840666745524589188306626150040 : Int) * 1928941786605078621307746644546131235687898064544849459631722661139745815686136474987197902771802739938455762425756437931534319616 - (11180049316686183625430647035213689147068062222556445279879842720475769968366731249577933256356672612747818603515625 : Int) * 164586676473350583754553433370322285243224721687533323556575350233235549670399675304083757025737474351479934641) * (21218359652655864834385213090007443592566878709993344055948949272537203972547501224859176930489830139323013386683320817246877515776 : Int) = (3236593752528388900018292760591664500909968227042843560803874725987318602148760594785410166502721178427633910557173095180840557565 : Int) * 164586676473350583754553433370322285243224721687533323556575350233235549670399675304083757025737474351479934641 * 1928941786605078621307746644546131235687898064544849459631722661139745815686136474987197902771802739938455762425756437931534319616 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G021082P04LogY * q11EdgeS004G021082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G021082P04LogY * q11EdgeS004G021082P04LogP6) / ((1 : Rat) - (q11EdgeS004G021082P04LogY ^ 2))))) = N3.frac (3236593752528388900018292760591664500909968227042843560803874725987318602148760594785410166502721178427633910557173095180840557565) (21218359652655864834385213090007443592566878709993344055948949272537203972547501224859176930489830139323013386683320817246877515776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G021082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (21218359652655864834385213090007443592566878709993344055948949272537203972547501224859176930489830139323013386683320817246877515776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (10117702318504269044106108231548044010432662348744079616522287975567438112519980060987080064053454465543276494352016838668288000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((3236593752528388900018292760591664500909968227042843560803874725987318602148760594785410166502721178427633910557173095180840557565 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 21218359652655864834385213090007443592566878709993344055948949272537203972547501224859176930489830139323013386683320817246877515776) * (10117702318504269044106108231548044010432662348744079616522287975567438112519980060987080064053454465543276494352016838668288000000000000000000000 : Int) = (8556385003029681244593213619298442750339730186247731586688892357649042673478956329295752859152203215014202111899358473971383196752986932911058721 : Int) * 21218359652655864834385213090007443592566878709993344055948949272537203972547501224859176930489830139323013386683320817246877515776 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G021082P04LogY * q11EdgeS004G021082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G021082P04LogY * q11EdgeS004G021082P04LogP6) / ((1 : Rat) - (q11EdgeS004G021082P04LogY ^ 2))))) + ((q11EdgeS004G021082P04LogK : Rat) * L2.lo)) = N3.frac (8556385003029681244593213619298442750339730186247731586688892357649042673478956329295752859152203215014202111899358473971383196752986932911058721) (10117702318504269044106108231548044010432662348744079616522287975567438112519980060987080064053454465543276494352016838668288000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (164586676473350583754553433370322285243224721687533323556575350233235549670399675304083757025737474351479934641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1928941786605078621307746644546131235687898064544849459631722661139745815686136474987197902771802739938455762425756437931534319616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (21218359652655864834385213090007443592566878709993344055948949272537203972547501224859176930489830139323013386683320817246877515776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((25105626332259890677395247209900006934253973888022444647346669671693888577081235840666745524589188306626150040 : Int) * 1928941786605078621307746644546131235687898064544849459631722661139745815686136474987197902771802739938455762425756437931534319616 + (11180049316686183625430647035213689147068062222556445279879842720475769968366731249577933256356672612747818603515625 : Int) * 164586676473350583754553433370322285243224721687533323556575350233235549670399675304083757025737474351479934641) * (21218359652655864834385213090007443592566878709993344055948949272537203972547501224859176930489830139323013386683320817246877515776 : Int) = (3236593752528634861103259856631423975144742928204079058172770967783475958688611061724714234590211892959273757354653547190117901315 : Int) * 164586676473350583754553433370322285243224721687533323556575350233235549670399675304083757025737474351479934641 * 1928941786605078621307746644546131235687898064544849459631722661139745815686136474987197902771802739938455762425756437931534319616 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G021082P04LogY * q11EdgeS004G021082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G021082P04LogY * q11EdgeS004G021082P04LogP6) / ((1 : Rat) - (q11EdgeS004G021082P04LogY ^ 2))))) = N3.frac (3236593752528634861103259856631423975144742928204079058172770967783475958688611061724714234590211892959273757354653547190117901315) (21218359652655864834385213090007443592566878709993344055948949272537203972547501224859176930489830139323013386683320817246877515776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (21218359652655864834385213090007443592566878709993344055948949272537203972547501224859176930489830139323013386683320817246877515776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1280695798016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (21218359652655864834385213090007443592566878709993344055948949272537203972547501224859176930489830139323013386683320817246877515776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((3236593752528634861103259856631423975144742928204079058172770967783475958688611061724714234590211892959273757354653547190117901315 : Int) * 1280695798016 + (1 : Int) * 21218359652655864834385213090007443592566878709993344055948949272537203972547501224859176930489830139323013386683320817246877515776) * (21218359652655864834385213090007443592566878709993344055948949272537203972547501224859176930489830139323013386683320817246877515776 : Int) = (3236593752545202698434752982555681378755915958018914220326520754242515275915442920898908379543650766201547648353588979888945538051 : Int) * 21218359652655864834385213090007443592566878709993344055948949272537203972547501224859176930489830139323013386683320817246877515776 * 1280695798016 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G021082P04LogY * q11EdgeS004G021082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G021082P04LogY * q11EdgeS004G021082P04LogP6) / ((1 : Rat) - (q11EdgeS004G021082P04LogY ^ 2))))) + ((q11EdgeS004G021082P04LogUp - q11EdgeS004G021082P04LogDown) / q11EdgeS004G021082P04LogDown)) = N3.frac (3236593752545202698434752982555681378755915958018914220326520754242515275915442920898908379543650766201547648353588979888945538051) (21218359652655864834385213090007443592566878709993344055948949272537203972547501224859176930489830139323013386683320817246877515776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G021082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (21218359652655864834385213090007443592566878709993344055948949272537203972547501224859176930489830139323013386683320817246877515776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (10117702318504269044106108231548044010432662348744079616522287975567438112519980060987080064053454465543276494352016838668288000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((3236593752545202698434752982555681378755915958018914220326520754242515275915442920898908379543650766201547648353588979888945538051 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 21218359652655864834385213090007443592566878709993344055948949272537203972547501224859176930489830139323013386683320817246877515776) * (10117702318504269044106108231548044010432662348744079616522287975567438112519980060987080064053454465543276494352016838668288000000000000000000000 : Int) = (8556385003037698688458836417081661488266372100646915862847803541466519908234773397102967318101042921911352587747988289477091888289262472698945759 : Int) * 21218359652655864834385213090007443592566878709993344055948949272537203972547501224859176930489830139323013386683320817246877515776 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G021082P04LogY * q11EdgeS004G021082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G021082P04LogY * q11EdgeS004G021082P04LogP6) / ((1 : Rat) - (q11EdgeS004G021082P04LogY ^ 2))))) + ((q11EdgeS004G021082P04LogUp - q11EdgeS004G021082P04LogDown) / q11EdgeS004G021082P04LogDown)) + ((q11EdgeS004G021082P04LogK : Rat) * L2.hi)) = N3.frac (8556385003037698688458836417081661488266372100646915862847803541466519908234773397102967318101042921911352587747988289477091888289262472698945759) (10117702318504269044106108231548044010432662348744079616522287975567438112519980060987080064053454465543276494352016838668288000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (10117702318504269044106108231548044010432662348744079616522287975567438112519980060987080064053454465543276494352016838668288000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (929840047315 : Int) * 10117702318504269044106108231548044010432662348744079616522287975567438112519980060987080064053454465543276494352016838668288000000000000000000000 ≤ (8556385003029681244593213619298442750339730186247731586688892357649042673478956329295752859152203215014202111899358473971383196752986932911058721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2224788883988405614578937211574002108272985014623983303463055926021584714507989526687685347047634323913867273417230394084420395095880558230634496 rfl
  have hInt114 : (8556385003029681244593213619298442750339730186247731586688892357649042673478956329295752859152203215014202111899358473971383196752986932911058721 : Int) * 1099511627776 < ((929840047315 : Int)+1) * 10117702318504269044106108231548044010432662348744079616522287975567438112519980060987080064053454465543276494352016838668288000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7892913434515863429527171019974041902159677334120096313059232049545853398011990534299394717005820141629409220934786444583867604904119441769365503 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G021082P04LogY * q11EdgeS004G021082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G021082P04LogY * q11EdgeS004G021082P04LogP6) / ((1 : Rat) - (q11EdgeS004G021082P04LogY ^ 2))))) + ((q11EdgeS004G021082P04LogK : Rat) * L2.lo))) = N3.frac (929840047315) 1099511627776 := root129_rdn_cert (929840047315 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (10117702318504269044106108231548044010432662348744079616522287975567438112519980060987080064053454465543276494352016838668288000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((929840047317 : Int)-1) * 10117702318504269044106108231548044010432662348744079616522287975567438112519980060987080064053454465543276494352016838668288000000000000000000000 < (8556385003037698688458836417081661488266372100646915862847803541466519908234773397102967318101042921911352587747988289477091888289262472698945759 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 922359320777764769114947894412356676356279191948648253906312014645852711581746180862481319982833774710534204993541606937525299728611477221801983 rfl
  have hInt118 : (8556385003037698688458836417081661488266372100646915862847803541466519908234773397102967318101042921911352587747988289477091888289262472698945759 : Int) * 1099511627776 ≤ (929840047317 : Int) * 10117702318504269044106108231548044010432662348744079616522287975567438112519980060987080064053454465543276494352016838668288000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9195342997726504274991160337135687334076383156795431362615975960921585400938233880124598744070620690832742289358475231730762700271388522778198016 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G021082P04LogY * q11EdgeS004G021082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G021082P04LogY * q11EdgeS004G021082P04LogP6) / ((1 : Rat) - (q11EdgeS004G021082P04LogY ^ 2))))) + ((q11EdgeS004G021082P04LogUp - q11EdgeS004G021082P04LogDown) / q11EdgeS004G021082P04LogDown)) + ((q11EdgeS004G021082P04LogK : Rat) * L2.hi))) = N3.frac (929840047317) 1099511627776 := root129_rup_cert (929840047317 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G021082P04LogPositive.lo = N3.frac (929840047315) (1099511627776) := rfl
  have hBridge121 : q11EdgeS004G021082P04LogPositive.hi = N3.frac (929840047317) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (929840047315 : Int) * 1099511627776 = (929840047315 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G021082P04LogY * q11EdgeS004G021082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G021082P04LogY * q11EdgeS004G021082P04LogP6) / ((1 : Rat) - (q11EdgeS004G021082P04LogY ^ 2))))) + ((q11EdgeS004G021082P04LogK : Rat) * L2.lo))) = q11EdgeS004G021082P04LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (929840047317 : Int) * 1099511627776 = (929840047317 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G021082P04LogY * q11EdgeS004G021082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G021082P04LogY * q11EdgeS004G021082P04LogP6) / ((1 : Rat) - (q11EdgeS004G021082P04LogY ^ 2))))) + ((q11EdgeS004G021082P04LogUp - q11EdgeS004G021082P04LogDown) / q11EdgeS004G021082P04LogDown)) + ((q11EdgeS004G021082P04LogK : Rat) * L2.hi))) = q11EdgeS004G021082P04LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G021082P04LogValue : QI := ⟨((929840047315 : Rat) / 1099511627776), ((929840047317 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G021082P04LogValue_exact : logI q11EdgeS004G021082P04LogArgument = q11EdgeS004G021082P04LogValue := by
  refine q11LogI082_exact q11EdgeS004G021082P04LogArgument q11EdgeS004G021082P04LogK q11EdgeS004G021082P04LogPositive q11EdgeS004G021082P04LogValue q11EdgeS004G021082P04LogK_exact q11EdgeS004G021082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G021082P04LogArgument = N3.frac (4873436342972362193847354531727299810834521) (2091987782978873614109490186272388025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2091987782978873614109490186272388025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2091987782978873614109490186272388024999999 rfl
  have hInt7 : (0 : Int) * 2091987782978873614109490186272388025000000 < (4873436342972362193847354531727299810834521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4873436342972362193847354531727299810834520 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G021082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G021082P04LogPositive.lo = N3.frac (929840047315) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G021082P04LogPositive.hi = N3.frac (929840047317) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G021082P04LogValue.lo = N3.frac (929840047315) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G021082P04LogValue.hi = N3.frac (929840047317) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (929840047315 : Int) * 1099511627776 = (929840047315 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G021082P04LogPositive.lo = q11EdgeS004G021082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (929840047317 : Int) * 1099511627776 = (929840047317 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G021082P04LogPositive.hi = q11EdgeS004G021082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G021082P04AtanMagnitude : Rat := ((1893727226199836648539 : Rat) / 1134563147525000000000)
def q11EdgeS004G021082P04AtanReduced : Rat := ((1134563147525000000000 : Rat) / 1893727226199836648539)
def q11EdgeS004G021082P04AtanRatio : Rat := ((375399068850163351461 : Rat) / 4922017599924673297078)
def q11EdgeS004G021082P04AtanDown : Rat := ((83859033999 : Rat) / 1099511627776)
def q11EdgeS004G021082P04AtanUp : Rat := ((5241189625 : Rat) / 68719476736)
def q11EdgeS004G021082P04AtanIndex : Nat := 2
theorem q11EdgeS004G021082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G021082P04AtanArgument = q11EdgeS004G021082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS004G021082P04AtanArgument = N3.frac (1893727226199836648539) (1134563147525000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1134563147525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1134563147524999999999 rfl
  have hInt5 : (0 : Int) * 1134563147525000000000 ≤ (1893727226199836648539 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1893727226199836648539 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G021082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G021082P04AtanMagnitude = N3.frac (1893727226199836648539) (1134563147525000000000) := rfl
  have hInt8 : (1134563147525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1134563147525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1893727226199836648539 : Int) * 1134563147525000000000 = (1893727226199836648539 : Int) * 1134563147525000000000 := rfl
  have hBridge11 : q11EdgeS004G021082P04AtanArgument = q11EdgeS004G021082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G021082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS004G021082P04AtanMagnitude = q11EdgeS004G021082P04AtanReduced := by
  have hBridge1 : q11EdgeS004G021082P04AtanMagnitude = N3.frac (1893727226199836648539) (1134563147525000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1134563147525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1134563147524999999999 rfl
  have hInt5 : (1 : Int) * 1134563147525000000000 < (1893727226199836648539 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 759164078674836648538 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G021082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1134563147525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1893727226199836648539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1893727226199836648539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1134563147525000000000 * (1893727226199836648539 : Int) = (1134563147525000000000 : Int) * 1 * (1893727226199836648539 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G021082P04AtanMagnitude) = N3.frac (1134563147525000000000) (1893727226199836648539) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G021082P04AtanReduced = N3.frac (1134563147525000000000) (1893727226199836648539) := rfl
  have hInt14 : (1893727226199836648539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1893727226199836648539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1134563147525000000000 : Int) * 1893727226199836648539 = (1134563147525000000000 : Int) * 1893727226199836648539 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G021082P04AtanMagnitude) = q11EdgeS004G021082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G021082P04AtanIndex_exact : atIdx q11EdgeS004G021082P04AtanReduced = q11EdgeS004G021082P04AtanIndex := by
  have hBridge1 : q11EdgeS004G021082P04AtanReduced = N3.frac (1134563147525000000000) (1893727226199836648539) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (1893727226199836648539 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1893727226199836648538 rfl
  have hInt12 : (1 : Int) * 1893727226199836648539 ≤ (1134563147525000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7182777954000163351461 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G021082P04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (1893727226199836648539 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1893727226199836648538 rfl
  have hInt24 : (3 : Int) * 1893727226199836648539 ≤ (1134563147525000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3395323501600490054383 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G021082P04AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (1893727226199836648539 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1893727226199836648538 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (1134563147525000000000 : Int) * 8 < (5 : Int) * 1893727226199836648539 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 392130950799183242694 rfl
  have hBridge37 : q11EdgeS004G021082P04AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G021082P04AtanIndex]
theorem q11EdgeS004G021082P04AtanRatio_exact : (q11EdgeS004G021082P04AtanReduced - (q11EdgeS004G021082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS004G021082P04AtanReduced * ((q11EdgeS004G021082P04AtanIndex : Rat) / 4)) = q11EdgeS004G021082P04AtanRatio := by
  have hBridge1 : q11EdgeS004G021082P04AtanReduced = N3.frac (1134563147525000000000) (1893727226199836648539) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G021082P04AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G021082P04AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G021082P04AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G021082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1893727226199836648539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3787454452399673297078 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1134563147525000000000 : Int) * 2 - (1 : Int) * 1893727226199836648539) * (3787454452399673297078 : Int) = (375399068850163351461 : Int) * 1893727226199836648539 * 2 := rfl
  have hBridge16 : (q11EdgeS004G021082P04AtanReduced - ((q11EdgeS004G021082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (375399068850163351461) (3787454452399673297078) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1893727226199836648539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1893727226199836648539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1134563147525000000000 : Int) * (1 : Int) * (1893727226199836648539 : Int) = (567281573762500000000 : Int) * 1893727226199836648539 * 2 := rfl
  have hBridge22 : (q11EdgeS004G021082P04AtanReduced * ((q11EdgeS004G021082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (567281573762500000000) (1893727226199836648539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1893727226199836648539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1893727226199836648539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1893727226199836648539 + (567281573762500000000 : Int) * 1) * (1893727226199836648539 : Int) = (2461008799962336648539 : Int) * 1 * 1893727226199836648539 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G021082P04AtanReduced * ((q11EdgeS004G021082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2461008799962336648539) (1893727226199836648539) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3787454452399673297078 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1893727226199836648539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4922017599924673297078 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2461008799962336648539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (375399068850163351461 : Int) * 1893727226199836648539 * (4922017599924673297078 : Int) = (375399068850163351461 : Int) * 3787454452399673297078 * (2461008799962336648539 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G021082P04AtanReduced - ((q11EdgeS004G021082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G021082P04AtanReduced * ((q11EdgeS004G021082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (375399068850163351461) (4922017599924673297078) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G021082P04AtanRatio = N3.frac (375399068850163351461) (4922017599924673297078) := rfl
  have hInt35 : (4922017599924673297078 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (4922017599924673297078 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (375399068850163351461 : Int) * 4922017599924673297078 = (375399068850163351461 : Int) * 4922017599924673297078 := rfl
  have hBridge38 : ((q11EdgeS004G021082P04AtanReduced - ((q11EdgeS004G021082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G021082P04AtanReduced * ((q11EdgeS004G021082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G021082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G021082P04AtanDown_exact : rdn q11EdgeS004G021082P04AtanRatio = q11EdgeS004G021082P04AtanDown := by
  have hBridge1 : q11EdgeS004G021082P04AtanRatio = N3.frac (375399068850163351461) (4922017599924673297078) := rfl
  have hInt2 : 0 < (4922017599924673297078 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (83859033999 : Int) * 4922017599924673297078 ≤ (375399068850163351461 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1278245349752268425814 rfl
  have hInt4 : (375399068850163351461 : Int) * 1099511627776 < ((83859033999 : Int)+1) * 4922017599924673297078 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3643772250172404871263 rfl
  have hBridge5 : (rdn q11EdgeS004G021082P04AtanRatio) = N3.frac (83859033999) 1099511627776 := root129_rdn_cert (83859033999 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G021082P04AtanDown = N3.frac (83859033999) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (83859033999 : Int) * 1099511627776 = (83859033999 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G021082P04AtanRatio) = q11EdgeS004G021082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G021082P04AtanUp_exact : rup q11EdgeS004G021082P04AtanRatio = q11EdgeS004G021082P04AtanUp := by
  have hBridge1 : q11EdgeS004G021082P04AtanRatio = N3.frac (375399068850163351461) (4922017599924673297078) := rfl
  have hInt2 : 0 < (4922017599924673297078 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((83859034000 : Int)-1) * 4922017599924673297078 < (375399068850163351461 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1278245349752268425813 rfl
  have hInt4 : (375399068850163351461 : Int) * 1099511627776 ≤ (83859034000 : Int) * 4922017599924673297078 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3643772250172404871264 rfl
  have hBridge5 : (rup q11EdgeS004G021082P04AtanRatio) = N3.frac (83859034000) 1099511627776 := root129_rup_cert (83859034000 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G021082P04AtanUp = N3.frac (5241189625) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (83859034000 : Int) * 68719476736 = (5241189625 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G021082P04AtanRatio) = q11EdgeS004G021082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G021082P04AtanH0 : Rat := ((992245210604157955328005750659569694675397652957595009865694696195524593354894628091678174343112446555316794652783971651517 : Rat) / (385 * 2 ^ 400))
def q11EdgeS004G021082P04AtanH1 : Rat := ((819496690778307235809373542934075542486392288705568443315207689450561178623545661288479670875466729 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS004G021082P04AtanH2 : Rat := ((135484491816447866727357203235695395592063021637843749178234072636394407677 : Rat) / (385 * 2 ^ 240))
def q11EdgeS004G021082P04AtanH3 : Rat := ((16004128494298609087438903708908354751105902483015 : Rat) / (77 * 2 ^ 160))
def q11EdgeS004G021082P04AtanH4 : Rat := ((13234892977511711980379927 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G021082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G021082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G021082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G021082P04AtanP1 : Rat := ((7032337583245437932001 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G021082P04AtanP2 : Rat := ((49453771884726286676069101165630927499864001 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G021082P04AtanP3 : Rat := ((347775618658207240961189302791793759730309155043023764614185796001 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G021082P04AtanP4 : Rat := ((2445675553626544140657947354067896282515025891479533752352641701131406968981873495728001 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G021082P04AtanP5 : Rat := ((17198816112192539856984821295390505223364356537394648292000205114592558897254351458178041961007656273429660001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G021082P04AtanP6 : Rat := ((120947880933098784427941819640551517377610165736285266343171988172251330800496232153081198246538819220562244165822527537381987592001 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G021082P04AtanH6_exact : hsum (-q11EdgeS004G021082P04AtanDown ^ 2) 6 0 = q11EdgeS004G021082P04AtanH6 := by
  have hBridge1 : q11EdgeS004G021082P04AtanDown = N3.frac (83859033999) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (83859033999 : Int) * (83859033999 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7032337583245437932001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G021082P04AtanDown * q11EdgeS004G021082P04AtanDown) = N3.frac (7032337583245437932001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P04AtanDown ^ 2) = (q11EdgeS004G021082P04AtanDown * q11EdgeS004G021082P04AtanDown) := pow_two q11EdgeS004G021082P04AtanDown
  have hBridge8 : (q11EdgeS004G021082P04AtanDown ^ 2) = N3.frac (7032337583245437932001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G021082P04AtanDown ^ 2)) = N3.frac (-7032337583245437932001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7032337583245437932001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G021082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G021082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G021082P04AtanH5_exact : hsum (-q11EdgeS004G021082P04AtanDown ^ 2) 5 1 = q11EdgeS004G021082P04AtanH5 := by
  have hBridge1 : q11EdgeS004G021082P04AtanDown = N3.frac (83859033999) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (83859033999 : Int) * (83859033999 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7032337583245437932001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G021082P04AtanDown * q11EdgeS004G021082P04AtanDown) = N3.frac (7032337583245437932001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P04AtanDown ^ 2) = (q11EdgeS004G021082P04AtanDown * q11EdgeS004G021082P04AtanDown) := pow_two q11EdgeS004G021082P04AtanDown
  have hBridge8 : (q11EdgeS004G021082P04AtanDown ^ 2) = N3.frac (7032337583245437932001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G021082P04AtanDown ^ 2)) = N3.frac (-7032337583245437932001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7032337583245437932001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G021082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G021082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-7032337583245437932001 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G021082P04AtanDown ^ 2)) * q11EdgeS004G021082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G021082P04AtanDown ^ 2)) * q11EdgeS004G021082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G021082P04AtanDown ^ 2)) * q11EdgeS004G021082P04AtanH6)) = q11EdgeS004G021082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G021082P04AtanDown ^ 2) 5 0 q11EdgeS004G021082P04AtanH6 q11EdgeS004G021082P04AtanH5 q11EdgeS004G021082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_01d9478486c377e8 : q11EdgeS004G021082P04AtanH4 = N3.frac (13234892977511711980379927) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G021082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082P04AtanH4_exact : hsum (-q11EdgeS004G021082P04AtanDown ^ 2) 4 2 = q11EdgeS004G021082P04AtanH4 := by
  have hBridge1 : q11EdgeS004G021082P04AtanDown = N3.frac (83859033999) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (83859033999 : Int) * (83859033999 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7032337583245437932001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G021082P04AtanDown * q11EdgeS004G021082P04AtanDown) = N3.frac (7032337583245437932001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P04AtanDown ^ 2) = (q11EdgeS004G021082P04AtanDown * q11EdgeS004G021082P04AtanDown) := pow_two q11EdgeS004G021082P04AtanDown
  have hBridge8 : (q11EdgeS004G021082P04AtanDown ^ 2) = N3.frac (7032337583245437932001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G021082P04AtanDown ^ 2)) = N3.frac (-7032337583245437932001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7032337583245437932001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G021082P04AtanH4 = N3.frac (13234892977511711980379927) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_01d9478486c377e8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G021082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-7032337583245437932001 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-7032337583245437932001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G021082P04AtanDown ^ 2)) * q11EdgeS004G021082P04AtanH5) = N3.frac (-7032337583245437932001) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-7032337583245437932001 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13234892977511711980379927 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G021082P04AtanDown ^ 2)) * q11EdgeS004G021082P04AtanH5)) = N3.frac (13234892977511711980379927) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13234892977511711980379927 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13234892977511711980379927 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G021082P04AtanDown ^ 2)) * q11EdgeS004G021082P04AtanH5)) = q11EdgeS004G021082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G021082P04AtanDown ^ 2) 4 1 q11EdgeS004G021082P04AtanH5 q11EdgeS004G021082P04AtanH4 q11EdgeS004G021082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a1ac65805c6e50f0 : q11EdgeS004G021082P04AtanH3 = N3.frac (16004128494298609087438903708908354751105902483015) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G021082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082P04AtanH3_exact : hsum (-q11EdgeS004G021082P04AtanDown ^ 2) 3 3 = q11EdgeS004G021082P04AtanH3 := by
  have hBridge1 : q11EdgeS004G021082P04AtanDown = N3.frac (83859033999) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (83859033999 : Int) * (83859033999 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7032337583245437932001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G021082P04AtanDown * q11EdgeS004G021082P04AtanDown) = N3.frac (7032337583245437932001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P04AtanDown ^ 2) = (q11EdgeS004G021082P04AtanDown * q11EdgeS004G021082P04AtanDown) := pow_two q11EdgeS004G021082P04AtanDown
  have hBridge8 : (q11EdgeS004G021082P04AtanDown ^ 2) = N3.frac (7032337583245437932001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G021082P04AtanDown ^ 2)) = N3.frac (-7032337583245437932001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7032337583245437932001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G021082P04AtanH3 = N3.frac (16004128494298609087438903708908354751105902483015) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a1ac65805c6e50f0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G021082P04AtanH4 = N3.frac (13234892977511711980379927) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_01d9478486c377e8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-7032337583245437932001 : Int) * (13234892977511711980379927 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-10341359477331858971661350138679780729907927103 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G021082P04AtanDown ^ 2)) * q11EdgeS004G021082P04AtanH4) = N3.frac (-10341359477331858971661350138679780729907927103) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-10341359477331858971661350138679780729907927103 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16004128494298609087438903708908354751105902483015 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G021082P04AtanDown ^ 2)) * q11EdgeS004G021082P04AtanH4)) = N3.frac (16004128494298609087438903708908354751105902483015) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16004128494298609087438903708908354751105902483015 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16004128494298609087438903708908354751105902483015 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G021082P04AtanDown ^ 2)) * q11EdgeS004G021082P04AtanH4)) = q11EdgeS004G021082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G021082P04AtanDown ^ 2) 3 2 q11EdgeS004G021082P04AtanH4 q11EdgeS004G021082P04AtanH3 q11EdgeS004G021082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e3c7b4c6387bed1b : q11EdgeS004G021082P04AtanH2 = N3.frac (135484491816447866727357203235695395592063021637843749178234072636394407677) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G021082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082P04AtanH2_exact : hsum (-q11EdgeS004G021082P04AtanDown ^ 2) 2 4 = q11EdgeS004G021082P04AtanH2 := by
  have hBridge1 : q11EdgeS004G021082P04AtanDown = N3.frac (83859033999) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (83859033999 : Int) * (83859033999 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7032337583245437932001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G021082P04AtanDown * q11EdgeS004G021082P04AtanDown) = N3.frac (7032337583245437932001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P04AtanDown ^ 2) = (q11EdgeS004G021082P04AtanDown * q11EdgeS004G021082P04AtanDown) := pow_two q11EdgeS004G021082P04AtanDown
  have hBridge8 : (q11EdgeS004G021082P04AtanDown ^ 2) = N3.frac (7032337583245437932001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G021082P04AtanDown ^ 2)) = N3.frac (-7032337583245437932001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7032337583245437932001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G021082P04AtanH2 = N3.frac (135484491816447866727357203235695395592063021637843749178234072636394407677) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e3c7b4c6387bed1b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G021082P04AtanH3 = N3.frac (16004128494298609087438903708908354751105902483015) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a1ac65805c6e50f0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-7032337583245437932001 : Int) * (16004128494298609087438903708908354751105902483015 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-112546434297545330111340864301866025330647684315782119425920972627463015 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G021082P04AtanDown ^ 2)) * q11EdgeS004G021082P04AtanH3) = N3.frac (-112546434297545330111340864301866025330647684315782119425920972627463015) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-112546434297545330111340864301866025330647684315782119425920972627463015 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135484491816447866727357203235695395592063021637843749178234072636394407677 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G021082P04AtanDown ^ 2)) * q11EdgeS004G021082P04AtanH3)) = N3.frac (135484491816447866727357203235695395592063021637843749178234072636394407677) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135484491816447866727357203235695395592063021637843749178234072636394407677 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135484491816447866727357203235695395592063021637843749178234072636394407677 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G021082P04AtanDown ^ 2)) * q11EdgeS004G021082P04AtanH3)) = q11EdgeS004G021082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G021082P04AtanDown ^ 2) 2 3 q11EdgeS004G021082P04AtanH3 q11EdgeS004G021082P04AtanH2 q11EdgeS004G021082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_27d61f32e98f9e95 : q11EdgeS004G021082P04AtanH1 = N3.frac (819496690778307235809373542934075542486392288705568443315207689450561178623545661288479670875466729) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G021082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082P04AtanH1_exact : hsum (-q11EdgeS004G021082P04AtanDown ^ 2) 1 5 = q11EdgeS004G021082P04AtanH1 := by
  have hBridge1 : q11EdgeS004G021082P04AtanDown = N3.frac (83859033999) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (83859033999 : Int) * (83859033999 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7032337583245437932001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G021082P04AtanDown * q11EdgeS004G021082P04AtanDown) = N3.frac (7032337583245437932001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P04AtanDown ^ 2) = (q11EdgeS004G021082P04AtanDown * q11EdgeS004G021082P04AtanDown) := pow_two q11EdgeS004G021082P04AtanDown
  have hBridge8 : (q11EdgeS004G021082P04AtanDown ^ 2) = N3.frac (7032337583245437932001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G021082P04AtanDown ^ 2)) = N3.frac (-7032337583245437932001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7032337583245437932001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G021082P04AtanH1 = N3.frac (819496690778307235809373542934075542486392288705568443315207689450561178623545661288479670875466729) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_27d61f32e98f9e95
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G021082P04AtanH2 = N3.frac (135484491816447866727357203235695395592063021637843749178234072636394407677) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e3c7b4c6387bed1b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-7032337583245437932001 : Int) * (135484491816447866727357203235695395592063021637843749178234072636394407677 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-952772683747715304236604647067340545216317467247624371467776520331138600666983490120244198371677 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G021082P04AtanDown ^ 2)) * q11EdgeS004G021082P04AtanH2) = N3.frac (-952772683747715304236604647067340545216317467247624371467776520331138600666983490120244198371677) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-952772683747715304236604647067340545216317467247624371467776520331138600666983490120244198371677 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (819496690778307235809373542934075542486392288705568443315207689450561178623545661288479670875466729 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G021082P04AtanDown ^ 2)) * q11EdgeS004G021082P04AtanH2)) = N3.frac (819496690778307235809373542934075542486392288705568443315207689450561178623545661288479670875466729) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (819496690778307235809373542934075542486392288705568443315207689450561178623545661288479670875466729 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (819496690778307235809373542934075542486392288705568443315207689450561178623545661288479670875466729 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G021082P04AtanDown ^ 2)) * q11EdgeS004G021082P04AtanH2)) = q11EdgeS004G021082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G021082P04AtanDown ^ 2) 1 4 q11EdgeS004G021082P04AtanH2 q11EdgeS004G021082P04AtanH1 q11EdgeS004G021082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_90d8197f03af56bf : q11EdgeS004G021082P04AtanH0 = N3.frac (992245210604157955328005750659569694675397652957595009865694696195524593354894628091678174343112446555316794652783971651517) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G021082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082P04AtanH0_exact : hsum (-q11EdgeS004G021082P04AtanDown ^ 2) 0 6 = q11EdgeS004G021082P04AtanH0 := by
  have hBridge1 : q11EdgeS004G021082P04AtanDown = N3.frac (83859033999) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (83859033999 : Int) * (83859033999 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7032337583245437932001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G021082P04AtanDown * q11EdgeS004G021082P04AtanDown) = N3.frac (7032337583245437932001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082P04AtanDown ^ 2) = (q11EdgeS004G021082P04AtanDown * q11EdgeS004G021082P04AtanDown) := pow_two q11EdgeS004G021082P04AtanDown
  have hBridge8 : (q11EdgeS004G021082P04AtanDown ^ 2) = N3.frac (7032337583245437932001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G021082P04AtanDown ^ 2)) = N3.frac (-7032337583245437932001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7032337583245437932001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G021082P04AtanH0 = N3.frac (992245210604157955328005750659569694675397652957595009865694696195524593354894628091678174343112446555316794652783971651517) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_90d8197f03af56bf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G021082P04AtanH1 = N3.frac (819496690778307235809373542934075542486392288705568443315207689450561178623545661288479670875466729) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_27d61f32e98f9e95
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-7032337583245437932001 : Int) * (819496690778307235809373542934075542486392288705568443315207689450561178623545661288479670875466729 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-1920992459301851689523130561589876941539077281656042574109156072624741121589231840735286669740618547505926556723813298243 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G021082P04AtanDown ^ 2)) * q11EdgeS004G021082P04AtanH1) = N3.frac (-1920992459301851689523130561589876941539077281656042574109156072624741121589231840735286669740618547505926556723813298243) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-1920992459301851689523130561589876941539077281656042574109156072624741121589231840735286669740618547505926556723813298243 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (992245210604157955328005750659569694675397652957595009865694696195524593354894628091678174343112446555316794652783971651517 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G021082P04AtanDown ^ 2)) * q11EdgeS004G021082P04AtanH1)) = N3.frac (992245210604157955328005750659569694675397652957595009865694696195524593354894628091678174343112446555316794652783971651517) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (992245210604157955328005750659569694675397652957595009865694696195524593354894628091678174343112446555316794652783971651517 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (992245210604157955328005750659569694675397652957595009865694696195524593354894628091678174343112446555316794652783971651517 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G021082P04AtanDown ^ 2)) * q11EdgeS004G021082P04AtanH1)) = q11EdgeS004G021082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G021082P04AtanDown ^ 2) 0 5 q11EdgeS004G021082P04AtanH1 q11EdgeS004G021082P04AtanH0 q11EdgeS004G021082P04AtanH1_exact hBridge33
theorem q11EdgeS004G021082P04AtanP0_exact : (q11EdgeS004G021082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G021082P04AtanP0 := by
  have hBridge1 : q11EdgeS004G021082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G021082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_1f8f29eb73993659 : q11EdgeS004G021082P04AtanP1 = N3.frac (7032337583245437932001) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G021082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082P04AtanP1_exact : (q11EdgeS004G021082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G021082P04AtanP1 := by
  have hBridge1 : q11EdgeS004G021082P04AtanP1 = N3.frac (7032337583245437932001) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1f8f29eb73993659
  have hBridge2 : q11EdgeS004G021082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G021082P04AtanDown = N3.frac (83859033999) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (83859033999 : Int) * (83859033999 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7032337583245437932001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G021082P04AtanDown * q11EdgeS004G021082P04AtanDown) = N3.frac (7032337583245437932001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082P04AtanDown ^ 2) = (q11EdgeS004G021082P04AtanDown * q11EdgeS004G021082P04AtanDown) := pow_two q11EdgeS004G021082P04AtanDown
  have hBridge10 : (q11EdgeS004G021082P04AtanDown ^ 2) = N3.frac (7032337583245437932001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (7032337583245437932001 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7032337583245437932001 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G021082P04AtanP0 * (q11EdgeS004G021082P04AtanDown ^ 2)) = N3.frac (7032337583245437932001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7032337583245437932001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (7032337583245437932001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G021082P04AtanP0 * (q11EdgeS004G021082P04AtanDown ^ 2)) = q11EdgeS004G021082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082P04AtanDown ^ 2) 0 q11EdgeS004G021082P04AtanP0 q11EdgeS004G021082P04AtanP1 q11EdgeS004G021082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_fa18c479df6d755f : q11EdgeS004G021082P04AtanP2 = N3.frac (49453771884726286676069101165630927499864001) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G021082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082P04AtanP2_exact : (q11EdgeS004G021082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G021082P04AtanP2 := by
  have hBridge1 : q11EdgeS004G021082P04AtanP2 = N3.frac (49453771884726286676069101165630927499864001) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fa18c479df6d755f
  have hBridge2 : q11EdgeS004G021082P04AtanP1 = N3.frac (7032337583245437932001) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1f8f29eb73993659
  have hBridge3 : q11EdgeS004G021082P04AtanDown = N3.frac (83859033999) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (83859033999 : Int) * (83859033999 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7032337583245437932001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G021082P04AtanDown * q11EdgeS004G021082P04AtanDown) = N3.frac (7032337583245437932001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082P04AtanDown ^ 2) = (q11EdgeS004G021082P04AtanDown * q11EdgeS004G021082P04AtanDown) := pow_two q11EdgeS004G021082P04AtanDown
  have hBridge10 : (q11EdgeS004G021082P04AtanDown ^ 2) = N3.frac (7032337583245437932001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7032337583245437932001 : Int) * (7032337583245437932001 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (49453771884726286676069101165630927499864001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G021082P04AtanP1 * (q11EdgeS004G021082P04AtanDown ^ 2)) = N3.frac (49453771884726286676069101165630927499864001) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (49453771884726286676069101165630927499864001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (49453771884726286676069101165630927499864001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G021082P04AtanP1 * (q11EdgeS004G021082P04AtanDown ^ 2)) = q11EdgeS004G021082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082P04AtanDown ^ 2) 1 q11EdgeS004G021082P04AtanP1 q11EdgeS004G021082P04AtanP2 q11EdgeS004G021082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2395fae993ab3dc8 : q11EdgeS004G021082P04AtanP3 = N3.frac (347775618658207240961189302791793759730309155043023764614185796001) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G021082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082P04AtanP3_exact : (q11EdgeS004G021082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G021082P04AtanP3 := by
  have hBridge1 : q11EdgeS004G021082P04AtanP3 = N3.frac (347775618658207240961189302791793759730309155043023764614185796001) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2395fae993ab3dc8
  have hBridge2 : q11EdgeS004G021082P04AtanP2 = N3.frac (49453771884726286676069101165630927499864001) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fa18c479df6d755f
  have hBridge3 : q11EdgeS004G021082P04AtanDown = N3.frac (83859033999) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (83859033999 : Int) * (83859033999 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7032337583245437932001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G021082P04AtanDown * q11EdgeS004G021082P04AtanDown) = N3.frac (7032337583245437932001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082P04AtanDown ^ 2) = (q11EdgeS004G021082P04AtanDown * q11EdgeS004G021082P04AtanDown) := pow_two q11EdgeS004G021082P04AtanDown
  have hBridge10 : (q11EdgeS004G021082P04AtanDown ^ 2) = N3.frac (7032337583245437932001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (49453771884726286676069101165630927499864001 : Int) * (7032337583245437932001 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (347775618658207240961189302791793759730309155043023764614185796001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G021082P04AtanP2 * (q11EdgeS004G021082P04AtanDown ^ 2)) = N3.frac (347775618658207240961189302791793759730309155043023764614185796001) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (347775618658207240961189302791793759730309155043023764614185796001 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (347775618658207240961189302791793759730309155043023764614185796001 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G021082P04AtanP2 * (q11EdgeS004G021082P04AtanDown ^ 2)) = q11EdgeS004G021082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082P04AtanDown ^ 2) 2 q11EdgeS004G021082P04AtanP2 q11EdgeS004G021082P04AtanP3 q11EdgeS004G021082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_8daaea48f6c24414 : q11EdgeS004G021082P04AtanP4 = N3.frac (2445675553626544140657947354067896282515025891479533752352641701131406968981873495728001) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G021082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082P04AtanP4_exact : (q11EdgeS004G021082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G021082P04AtanP4 := by
  have hBridge1 : q11EdgeS004G021082P04AtanP4 = N3.frac (2445675553626544140657947354067896282515025891479533752352641701131406968981873495728001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8daaea48f6c24414
  have hBridge2 : q11EdgeS004G021082P04AtanP3 = N3.frac (347775618658207240961189302791793759730309155043023764614185796001) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2395fae993ab3dc8
  have hBridge3 : q11EdgeS004G021082P04AtanDown = N3.frac (83859033999) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (83859033999 : Int) * (83859033999 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7032337583245437932001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G021082P04AtanDown * q11EdgeS004G021082P04AtanDown) = N3.frac (7032337583245437932001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082P04AtanDown ^ 2) = (q11EdgeS004G021082P04AtanDown * q11EdgeS004G021082P04AtanDown) := pow_two q11EdgeS004G021082P04AtanDown
  have hBridge10 : (q11EdgeS004G021082P04AtanDown ^ 2) = N3.frac (7032337583245437932001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (347775618658207240961189302791793759730309155043023764614185796001 : Int) * (7032337583245437932001 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (2445675553626544140657947354067896282515025891479533752352641701131406968981873495728001 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G021082P04AtanP3 * (q11EdgeS004G021082P04AtanDown ^ 2)) = N3.frac (2445675553626544140657947354067896282515025891479533752352641701131406968981873495728001) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2445675553626544140657947354067896282515025891479533752352641701131406968981873495728001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (2445675553626544140657947354067896282515025891479533752352641701131406968981873495728001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G021082P04AtanP3 * (q11EdgeS004G021082P04AtanDown ^ 2)) = q11EdgeS004G021082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082P04AtanDown ^ 2) 3 q11EdgeS004G021082P04AtanP3 q11EdgeS004G021082P04AtanP4 q11EdgeS004G021082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_cdd7ea7b87121c5d : q11EdgeS004G021082P04AtanP5 = N3.frac (17198816112192539856984821295390505223364356537394648292000205114592558897254351458178041961007656273429660001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G021082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082P04AtanP5_exact : (q11EdgeS004G021082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G021082P04AtanP5 := by
  have hBridge1 : q11EdgeS004G021082P04AtanP5 = N3.frac (17198816112192539856984821295390505223364356537394648292000205114592558897254351458178041961007656273429660001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cdd7ea7b87121c5d
  have hBridge2 : q11EdgeS004G021082P04AtanP4 = N3.frac (2445675553626544140657947354067896282515025891479533752352641701131406968981873495728001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8daaea48f6c24414
  have hBridge3 : q11EdgeS004G021082P04AtanDown = N3.frac (83859033999) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (83859033999 : Int) * (83859033999 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7032337583245437932001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G021082P04AtanDown * q11EdgeS004G021082P04AtanDown) = N3.frac (7032337583245437932001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082P04AtanDown ^ 2) = (q11EdgeS004G021082P04AtanDown * q11EdgeS004G021082P04AtanDown) := pow_two q11EdgeS004G021082P04AtanDown
  have hBridge10 : (q11EdgeS004G021082P04AtanDown ^ 2) = N3.frac (7032337583245437932001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2445675553626544140657947354067896282515025891479533752352641701131406968981873495728001 : Int) * (7032337583245437932001 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (17198816112192539856984821295390505223364356537394648292000205114592558897254351458178041961007656273429660001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G021082P04AtanP4 * (q11EdgeS004G021082P04AtanDown ^ 2)) = N3.frac (17198816112192539856984821295390505223364356537394648292000205114592558897254351458178041961007656273429660001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17198816112192539856984821295390505223364356537394648292000205114592558897254351458178041961007656273429660001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (17198816112192539856984821295390505223364356537394648292000205114592558897254351458178041961007656273429660001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G021082P04AtanP4 * (q11EdgeS004G021082P04AtanDown ^ 2)) = q11EdgeS004G021082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082P04AtanDown ^ 2) 4 q11EdgeS004G021082P04AtanP4 q11EdgeS004G021082P04AtanP5 q11EdgeS004G021082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_9157d268c83e37e5 : q11EdgeS004G021082P04AtanP6 = N3.frac (120947880933098784427941819640551517377610165736285266343171988172251330800496232153081198246538819220562244165822527537381987592001) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G021082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082P04AtanP6_exact : (q11EdgeS004G021082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G021082P04AtanP6 := by
  have hBridge1 : q11EdgeS004G021082P04AtanP6 = N3.frac (120947880933098784427941819640551517377610165736285266343171988172251330800496232153081198246538819220562244165822527537381987592001) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_9157d268c83e37e5
  have hBridge2 : q11EdgeS004G021082P04AtanP5 = N3.frac (17198816112192539856984821295390505223364356537394648292000205114592558897254351458178041961007656273429660001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cdd7ea7b87121c5d
  have hBridge3 : q11EdgeS004G021082P04AtanDown = N3.frac (83859033999) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (83859033999 : Int) * (83859033999 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7032337583245437932001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G021082P04AtanDown * q11EdgeS004G021082P04AtanDown) = N3.frac (7032337583245437932001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082P04AtanDown ^ 2) = (q11EdgeS004G021082P04AtanDown * q11EdgeS004G021082P04AtanDown) := pow_two q11EdgeS004G021082P04AtanDown
  have hBridge10 : (q11EdgeS004G021082P04AtanDown ^ 2) = N3.frac (7032337583245437932001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17198816112192539856984821295390505223364356537394648292000205114592558897254351458178041961007656273429660001 : Int) * (7032337583245437932001 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (120947880933098784427941819640551517377610165736285266343171988172251330800496232153081198246538819220562244165822527537381987592001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G021082P04AtanP5 * (q11EdgeS004G021082P04AtanDown ^ 2)) = N3.frac (120947880933098784427941819640551517377610165736285266343171988172251330800496232153081198246538819220562244165822527537381987592001) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (120947880933098784427941819640551517377610165736285266343171988172251330800496232153081198246538819220562244165822527537381987592001 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (120947880933098784427941819640551517377610165736285266343171988172251330800496232153081198246538819220562244165822527537381987592001 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G021082P04AtanP5 * (q11EdgeS004G021082P04AtanDown ^ 2)) = q11EdgeS004G021082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082P04AtanDown ^ 2) 5 q11EdgeS004G021082P04AtanP5 q11EdgeS004G021082P04AtanP6 q11EdgeS004G021082P04AtanP5_exact hBridge19
def q11EdgeS004G021082P04AtanSeries : QI := ⟨((100593175890065395622265696831014374957611244153046283802736412677703158932522091783178702671538295168961679564155700709589840518416288068559992287036181353653 : Rat) / (385 * 2 ^ 520)), ((100593175891267869566506095556696442323813190090025206213713317518605783655764120192060299996303998511529262465489104819749529455697383940810173231660608482123 : Rat) / (385 * 2 ^ 520))⟩
def q11EdgeS004G021082P04AtanShifted : QI := ⟨((68024752379263723623674376991512650168796231066606629705902842745837297965622524983267288401975975330147767648195181082987766163218808145834274738322984819478130634745037989 : Rat) / (36716461181640625 * 2 ^ 520)), ((13604950475875680095095476294665925910383085817523636324124699849830076532946710780969993904523341278275517115152355882735111568467277634443007118366851689969919654560664543 : Rat) / (7343292236328125 * 2 ^ 520))⟩
def q11EdgeS004G021082P04AtanPositive : QI := ⟨((25987140085595254827935239308522789400607397625095041552606551990635935696428847599557537630006380690077776604502093851299468287019443896167426679887190949591593028742149153 : Rat) / (7343292236328125 * 2 ^ 520)), ((129935700428090950992109328716450933696133725163126072514555120050356053153230800507728875026480534363433730442849804137436678800909354820887168574832311316492198523329985371 : Rat) / (36716461181640625 * 2 ^ 520))⟩
def q11EdgeS004G021082P04AtanValue : QI := ⟨((1133625892759 : Rat) / 1099511627776), ((1133625892761 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_3af127505d62c62d : q11EdgeS004G021082P04AtanSeries.lo = N3.frac (100593175890065395622265696831014374957611244153046283802736412677703158932522091783178702671538295168961679564155700709589840518416288068559992287036181353653) (((385 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G021082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ab8e55d41df9a513 : q11EdgeS004G021082P04AtanSeries.hi = N3.frac (100593175891267869566506095556696442323813190090025206213713317518605783655764120192060299996303998511529262465489104819749529455697383940810173231660608482123) (((385 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G021082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082P04AtanSeries_exact : atser q11EdgeS004G021082P04AtanRatio = q11EdgeS004G021082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G021082P04AtanRatio q11EdgeS004G021082P04AtanDown q11EdgeS004G021082P04AtanUp q11EdgeS004G021082P04AtanH0 q11EdgeS004G021082P04AtanP6 q11EdgeS004G021082P04AtanSeries
    q11EdgeS004G021082P04AtanDown_exact q11EdgeS004G021082P04AtanUp_exact q11EdgeS004G021082P04AtanH0_exact q11EdgeS004G021082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G021082P04AtanDown = N3.frac (83859033999) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G021082P04AtanUp = N3.frac (5241189625) (68719476736) := rfl
  have hBridge6 : q11EdgeS004G021082P04AtanH0 = N3.frac (992245210604157955328005750659569694675397652957595009865694696195524593354894628091678174343112446555316794652783971651517) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_90d8197f03af56bf
  have hBridge7 : q11EdgeS004G021082P04AtanP6 = N3.frac (120947880933098784427941819640551517377610165736285266343171988172251330800496232153081198246538819220562244165822527537381987592001) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_9157d268c83e37e5
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (83859033999 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 83859033999 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G021082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (83859033999 : Int) * (992245210604157955328005750659569694675397652957595009865694696195524593354894628091678174343112446555316794652783971651517 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (83208724851398997306617557441428371700494221048215762837600031952014472825788758090202500511205316147162381517003512478726816282926483 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G021082P04AtanDown * q11EdgeS004G021082P04AtanH0) = N3.frac (83208724851398997306617557441428371700494221048215762837600031952014472825788758090202500511205316147162381517003512478726816282926483) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (83859033999 : Int) * (120947880933098784427941819640551517377610165736285266343171988172251330800496232153081198246538819220562244165822527537381987592001 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (10142572459275734807768344818830935654880050209847171018234830157641250217971809418196633176364158025090443913397450730557429840927807999441999 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G021082P04AtanDown * q11EdgeS004G021082P04AtanP6) = N3.frac (10142572459275734807768344818830935654880050209847171018234830157641250217971809418196633176364158025090443913397450730557429840927807999441999) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (10142572459275734807768344818830935654880050209847171018234830157641250217971809418196633176364158025090443913397450730557429840927807999441999 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (780197881482748831366795755294687358067696169988243924479602319818557709074754570630510244335704463468495685645957748504417680071369846110923 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G021082P04AtanDown * q11EdgeS004G021082P04AtanP6) / (13 : Rat)) = N3.frac (780197881482748831366795755294687358067696169988243924479602319818557709074754570630510244335704463468495685645957748504417680071369846110923) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : ((83208724851398997306617557441428371700494221048215762837600031952014472825788758090202500511205316147162381517003512478726816282926483 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (780197881482748831366795755294687358067696169988243924479602319818557709074754570630510244335704463468495685645957748504417680071369846110923 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((385 * 2 ^ 520 : Nat) : Int) : Int) = (100593175890065395622265696831014374957611244153046283802736412677703158932522091783178702671538295168961679564155700709589840518416288068559992287036181353653 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G021082P04AtanDown * q11EdgeS004G021082P04AtanH0) - ((q11EdgeS004G021082P04AtanDown * q11EdgeS004G021082P04AtanP6) / (13 : Rat))) = N3.frac (100593175890065395622265696831014374957611244153046283802736412677703158932522091783178702671538295168961679564155700709589840518416288068559992287036181353653) (((385 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt37 : ((83208724851398997306617557441428371700494221048215762837600031952014472825788758090202500511205316147162381517003512478726816282926483 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (780197881482748831366795755294687358067696169988243924479602319818557709074754570630510244335704463468495685645957748504417680071369846110923 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((385 * 2 ^ 520 : Nat) : Int) : Int) = (100593175890065996374634438547614527390342821062311995928787303625525008226308352072614690232557680661849818056592571451267787905882636470173647241817686764363 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G021082P04AtanDown * q11EdgeS004G021082P04AtanH0) + ((q11EdgeS004G021082P04AtanDown * q11EdgeS004G021082P04AtanP6) / (13 : Rat))) = N3.frac (100593175890065996374634438547614527390342821062311995928787303625525008226308352072614690232557680661849818056592571451267787905882636470173647241817686764363) (((385 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((5241189625 : Int) * 1099511627776 - (83859033999 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G021082P04AtanUp - q11EdgeS004G021082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt47 : ((100593175890065996374634438547614527390342821062311995928787303625525008226308352072614690232557680661849818056592571451267787905882636470173647241817686764363 : Int) * 1099511627776 + (1 : Int) * ((385 * 2 ^ 520 : Nat) : Int)) * (((385 * 2 ^ 520 : Nat) : Int) : Int) = (100593175891267869566506095556696442323813190090025206213713317518605783655764120192060299996303998511529262465489104819749529455697383940810173231660608482123 : Int) * ((385 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G021082P04AtanDown * q11EdgeS004G021082P04AtanH0) + ((q11EdgeS004G021082P04AtanDown * q11EdgeS004G021082P04AtanP6) / (13 : Rat))) + (q11EdgeS004G021082P04AtanUp - q11EdgeS004G021082P04AtanDown)) = N3.frac (100593175891267869566506095556696442323813190090025206213713317518605783655764120192060299996303998511529262465489104819749529455697383940810173231660608482123) (((385 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G021082P04AtanSeries.lo = N3.frac (100593175890065395622265696831014374957611244153046283802736412677703158932522091783178702671538295168961679564155700709589840518416288068559992287036181353653) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3af127505d62c62d
  have hBridge52 : q11EdgeS004G021082P04AtanSeries.hi = N3.frac (100593175891267869566506095556696442323813190090025206213713317518605783655764120192060299996303998511529262465489104819749529455697383940810173231660608482123) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ab8e55d41df9a513
  have hInt53 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt54 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt55 : (100593175890065395622265696831014374957611244153046283802736412677703158932522091783178702671538295168961679564155700709589840518416288068559992287036181353653 : Int) * ((385 * 2 ^ 520 : Nat) : Int) = (100593175890065395622265696831014374957611244153046283802736412677703158932522091783178702671538295168961679564155700709589840518416288068559992287036181353653 : Int) * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G021082P04AtanDown * q11EdgeS004G021082P04AtanH0) - ((q11EdgeS004G021082P04AtanDown * q11EdgeS004G021082P04AtanP6) / (13 : Rat))) = q11EdgeS004G021082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt58 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt59 : (100593175891267869566506095556696442323813190090025206213713317518605783655764120192060299996303998511529262465489104819749529455697383940810173231660608482123 : Int) * ((385 * 2 ^ 520 : Nat) : Int) = (100593175891267869566506095556696442323813190090025206213713317518605783655764120192060299996303998511529262465489104819749529455697383940810173231660608482123 : Int) * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G021082P04AtanDown * q11EdgeS004G021082P04AtanH0) + ((q11EdgeS004G021082P04AtanDown * q11EdgeS004G021082P04AtanP6) / (13 : Rat))) + (q11EdgeS004G021082P04AtanUp - q11EdgeS004G021082P04AtanDown)) = q11EdgeS004G021082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_4c892a5cc7b8a80c : q11EdgeS004G021082P04AtanShifted.lo = N3.frac (68024752379263723623674376991512650168796231066606629705902842745837297965622524983267288401975975330147767648195181082987766163218808145834274738322984819478130634745037989) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G021082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c67e76c466a37df7 : q11EdgeS004G021082P04AtanShifted.hi = N3.frac (13604950475875680095095476294665925910383085817523636324124699849830076532946710780969993904523341278275517115152355882735111568467277634443007118366851689969919654560664543) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G021082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082P04AtanShifted_exact : atanS q11EdgeS004G021082P04AtanReduced = q11EdgeS004G021082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G021082P04AtanReduced q11EdgeS004G021082P04AtanRatio q11EdgeS004G021082P04AtanIndex q11EdgeS004G021082P04AtanSeries q11EdgeS004G021082P04AtanShifted
    q11EdgeS004G021082P04AtanIndex_exact q11EdgeS004G021082P04AtanRatio_exact q11EdgeS004G021082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G021082P04AtanSeries.lo = N3.frac (100593175890065395622265696831014374957611244153046283802736412677703158932522091783178702671538295168961679564155700709589840518416288068559992287036181353653) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3af127505d62c62d
  have hBridge9 : q11EdgeS004G021082P04AtanSeries.hi = N3.frac (100593175891267869566506095556696442323813190090025206213713317518605783655764120192060299996303998511529262465489104819749529455697383940810173231660608482123) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ab8e55d41df9a513
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt12 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt13 : ((463647609000806116214 : Int) * ((385 * 2 ^ 520 : Nat) : Int) + (100593175890065395622265696831014374957611244153046283802736412677703158932522091783178702671538295168961679564155700709589840518416288068559992287036181353653 : Int) * 1000000000000000000000) * (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) = (68024752379263723623674376991512650168796231066606629705902842745837297965622524983267288401975975330147767648195181082987766163218808145834274738322984819478130634745037989 : Int) * 1000000000000000000000 * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G021082P04AtanSeries.lo) = N3.frac (68024752379263723623674376991512650168796231066606629705902842745837297965622524983267288401975975330147767648195181082987766163218808145834274738322984819478130634745037989) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt17 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt18 : ((463647609000806116215 : Int) * ((385 * 2 ^ 520 : Nat) : Int) + (100593175891267869566506095556696442323813190090025206213713317518605783655764120192060299996303998511529262465489104819749529455697383940810173231660608482123 : Int) * 1000000000000000000000) * (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) = (13604950475875680095095476294665925910383085817523636324124699849830076532946710780969993904523341278275517115152355882735111568467277634443007118366851689969919654560664543 : Int) * 1000000000000000000000 * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G021082P04AtanSeries.hi) = N3.frac (13604950475875680095095476294665925910383085817523636324124699849830076532946710780969993904523341278275517115152355882735111568467277634443007118366851689969919654560664543) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G021082P04AtanShifted.lo = N3.frac (68024752379263723623674376991512650168796231066606629705902842745837297965622524983267288401975975330147767648195181082987766163218808145834274738322984819478130634745037989) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4c892a5cc7b8a80c
  have hBridge21 : q11EdgeS004G021082P04AtanShifted.hi = N3.frac (13604950475875680095095476294665925910383085817523636324124699849830076532946710780969993904523341278275517115152355882735111568467277634443007118366851689969919654560664543) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c67e76c466a37df7
  have hInt22 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt23 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt24 : (68024752379263723623674376991512650168796231066606629705902842745837297965622524983267288401975975330147767648195181082987766163218808145834274738322984819478130634745037989 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) = (68024752379263723623674376991512650168796231066606629705902842745837297965622524983267288401975975330147767648195181082987766163218808145834274738322984819478130634745037989 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G021082P04AtanSeries.lo) = q11EdgeS004G021082P04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt27 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt28 : (13604950475875680095095476294665925910383085817523636324124699849830076532946710780969993904523341278275517115152355882735111568467277634443007118366851689969919654560664543 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) = (13604950475875680095095476294665925910383085817523636324124699849830076532946710780969993904523341278275517115152355882735111568467277634443007118366851689969919654560664543 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G021082P04AtanSeries.hi) = q11EdgeS004G021082P04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G021082P04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_c81755c14eb7af9b : q11EdgeS004G021082P04AtanPositive.lo = N3.frac (25987140085595254827935239308522789400607397625095041552606551990635935696428847599557537630006380690077776604502093851299468287019443896167426679887190949591593028742149153) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G021082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3fff4efa07a97c89 : q11EdgeS004G021082P04AtanPositive.hi = N3.frac (129935700428090950992109328716450933696133725163126072514555120050356053153230800507728875026480534363433730442849804137436678800909354820887168574832311316492198523329985371) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G021082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082P04AtanPositive_exact : atanP q11EdgeS004G021082P04AtanMagnitude = q11EdgeS004G021082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G021082P04AtanMagnitude q11EdgeS004G021082P04AtanReduced q11EdgeS004G021082P04AtanShifted q11EdgeS004G021082P04AtanPositive
    q11EdgeS004G021082P04AtanReduced_exact q11EdgeS004G021082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G021082P04AtanMagnitude = N3.frac (1893727226199836648539) (1134563147525000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1134563147525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1134563147524999999999 rfl
  have hInt7 : (1 : Int) * 1134563147525000000000 < (1893727226199836648539 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 759164078674836648538 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G021082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G021082P04AtanShifted.lo = N3.frac (68024752379263723623674376991512650168796231066606629705902842745837297965622524983267288401975975330147767648195181082987766163218808145834274738322984819478130634745037989) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4c892a5cc7b8a80c
  have hBridge24 : q11EdgeS004G021082P04AtanShifted.hi = N3.frac (13604950475875680095095476294665925910383085817523636324124699849830076532946710780969993904523341278275517115152355882735111568467277634443007118366851689969919654560664543) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c67e76c466a37df7
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt32 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt33 : ((157079632679489661923 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) - (13604950475875680095095476294665925910383085817523636324124699849830076532946710780969993904523341278275517115152355882735111568467277634443007118366851689969919654560664543 : Int) * 100000000000000000000) * (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) = (25987140085595254827935239308522789400607397625095041552606551990635935696428847599557537630006380690077776604502093851299468287019443896167426679887190949591593028742149153 : Int) * 100000000000000000000 * ((7343292236328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G021082P04AtanShifted.hi) = N3.frac (25987140085595254827935239308522789400607397625095041552606551990635935696428847599557537630006380690077776604502093851299468287019443896167426679887190949591593028742149153) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt42 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt43 : ((314159265358979323847 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) - (68024752379263723623674376991512650168796231066606629705902842745837297965622524983267288401975975330147767648195181082987766163218808145834274738322984819478130634745037989 : Int) * 200000000000000000000) * (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) = (129935700428090950992109328716450933696133725163126072514555120050356053153230800507728875026480534363433730442849804137436678800909354820887168574832311316492198523329985371 : Int) * 200000000000000000000 * ((36716461181640625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G021082P04AtanShifted.lo) = N3.frac (129935700428090950992109328716450933696133725163126072514555120050356053153230800507728875026480534363433730442849804137436678800909354820887168574832311316492198523329985371) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G021082P04AtanPositive.lo = N3.frac (25987140085595254827935239308522789400607397625095041552606551990635935696428847599557537630006380690077776604502093851299468287019443896167426679887190949591593028742149153) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c81755c14eb7af9b
  have hBridge46 : q11EdgeS004G021082P04AtanPositive.hi = N3.frac (129935700428090950992109328716450933696133725163126072514555120050356053153230800507728875026480534363433730442849804137436678800909354820887168574832311316492198523329985371) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3fff4efa07a97c89
  have hInt47 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt48 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt49 : (25987140085595254827935239308522789400607397625095041552606551990635935696428847599557537630006380690077776604502093851299468287019443896167426679887190949591593028742149153 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) = (25987140085595254827935239308522789400607397625095041552606551990635935696428847599557537630006380690077776604502093851299468287019443896167426679887190949591593028742149153 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G021082P04AtanShifted.hi) = q11EdgeS004G021082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt52 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt53 : (129935700428090950992109328716450933696133725163126072514555120050356053153230800507728875026480534363433730442849804137436678800909354820887168574832311316492198523329985371 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) = (129935700428090950992109328716450933696133725163126072514555120050356053153230800507728875026480534363433730442849804137436678800909354820887168574832311316492198523329985371 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G021082P04AtanShifted.lo) = q11EdgeS004G021082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G021082P04AtanValue_exact : atanI q11EdgeS004G021082P04AtanArgument = q11EdgeS004G021082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G021082P04AtanArgument q11EdgeS004G021082P04AtanMagnitude q11EdgeS004G021082P04AtanPositive q11EdgeS004G021082P04AtanValue
    q11EdgeS004G021082P04AtanMagnitude_exact q11EdgeS004G021082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G021082P04AtanArgument = N3.frac (1893727226199836648539) (1134563147525000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1134563147525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1134563147524999999999 rfl
  have hInt7 : (0 : Int) * 1134563147525000000000 ≤ (1893727226199836648539 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1893727226199836648539 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G021082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G021082P04AtanPositive.lo = N3.frac (25987140085595254827935239308522789400607397625095041552606551990635935696428847599557537630006380690077776604502093851299468287019443896167426679887190949591593028742149153) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c81755c14eb7af9b
  have hBridge10 : q11EdgeS004G021082P04AtanPositive.hi = N3.frac (129935700428090950992109328716450933696133725163126072514555120050356053153230800507728875026480534363433730442849804137436678800909354820887168574832311316492198523329985371) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3fff4efa07a97c89
  have hInt11 : 0 < ((7343292236328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt12 : (1133625892759 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) ≤ (25987140085595254827935239308522789400607397625095041552606551990635935696428847599557537630006380690077776604502093851299468287019443896167426679887190949591593028742149153 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 21819131244849130206154023229074852060691793106534114574814895822525661606273805802352450837016522507348372329064100517980026456390635447170758776879056637214368995609673728 rfl
  have hInt13 : (25987140085595254827935239308522789400607397625095041552606551990635935696428847599557537630006380690077776604502093851299468287019443896167426679887190949591593028742149153 : Int) * 1099511627776 < ((1133625892759 : Int)+1) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3385976435951162192947537436497661411376350647997484304206447711814568626042188270248728873892939502713455138718112028790946419012682079339870885559138562785631004390326271 rfl
  have hBridge14 : (rdn q11EdgeS004G021082P04AtanPositive.lo) = N3.frac (1133625892759) 1099511627776 := root129_rdn_cert (1133625892759 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((36716461181640625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt16 : ((1133625892761 : Int)-1) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) < (129935700428090950992109328716450933696133725163126072514555120050356053153230800507728875026480534363433730442849804137436678800909354820887168574832311316492198523329985371 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 109158650507225491684924951419156375444848748880384502986593017417770104775599623198199528879108602113289309529195422850966167857766050589406322220988952791495727258477264895 rfl
  have hInt17 : (129935700428090950992109328716450933696133725163126072514555120050356053153230800507728875026480534363433730442849804137436678800909354820887168574832311316492198523329985371 : Int) * 1099511627776 ≤ (1133625892761 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 16866887896775970310582851908706191915491969892273491408513700253931046385980347164806369675438707937019827809715639882888696519250537043146826091202023208504272741522735104 rfl
  have hBridge18 : (rup q11EdgeS004G021082P04AtanPositive.hi) = N3.frac (1133625892761) 1099511627776 := root129_rup_cert (1133625892761 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G021082P04AtanValue.lo = N3.frac (1133625892759) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G021082P04AtanValue.hi = N3.frac (1133625892761) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1133625892759 : Int) * 1099511627776 = (1133625892759 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G021082P04AtanPositive.lo) = q11EdgeS004G021082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1133625892761 : Int) * 1099511627776 = (1133625892761 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G021082P04AtanPositive.hi) = q11EdgeS004G021082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G021082P04 : EV := ⟨⟨((1824108163 : Rat) / 34359738368), ((58371461219 : Rat) / 1099511627776)⟩, ⟨((929840047315 : Rat) / 2199023255552), ((929840047317 : Rat) / 2199023255552)⟩, ⟨((1133625892759 : Rat) / 1099511627776), ((1133625892761 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G021082P04AtU_exact : edge q11EdgeS004G021082P04U q11EdgeS004G021082Y = q11EdgeS004G021082P04 := by
  refine q11Edge082_exact q11EdgeS004G021082P04U q11EdgeS004G021082Y q11EdgeS004G021082P04LogArgument q11EdgeS004G021082P04AtanArgument q11EdgeS004G021082P04LogValue q11EdgeS004G021082P04AtanValue q11EdgeS004G021082P04
    q11EdgeS004G021082P04LogArgument_exact q11EdgeS004G021082P04AtanArgument_exact q11EdgeS004G021082P04LogValue_exact q11EdgeS004G021082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G021082P04U = N3.frac (1893727226199836648539) (1446370555210134805000) := rfl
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
  have hInt17 : 0 < (1446370555210134805000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1446370555210134804999 rfl
  have hInt18 : (0 : Int) * 1446370555210134805000 ≤ (1893727226199836648539 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1893727226199836648539 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G021082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (289274111042026961 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 289274111042026960 rfl
  have hInt22 : (0 : Int) * 289274111042026961 ≤ (226912629505000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 226912629505000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G021082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G021082P04LogValue.lo = N3.frac (929840047315) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G021082P04LogValue.hi = N3.frac (929840047317) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (929840047315 : Int) * (2199023255552 : Int) = (929840047315 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082P04LogValue.lo) = N3.frac (929840047315) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (929840047317 : Int) * (2199023255552 : Int) = (929840047317 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082P04LogValue.hi) = N3.frac (929840047317) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G021082P04AtanValue.lo = N3.frac (1133625892759) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G021082P04AtanValue.hi = N3.frac (1133625892761) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((929840047315 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1269183208237 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082P04LogValue.lo) - (1 : Rat)) = N3.frac (-1269183208237) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1446370555210134805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (3180602487052744394355884687360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1893727226199836648539 : Int) * (-1269183208237 : Int) * (3180602487052744394355884687360000 : Int) = (-2403486796474063679278057818815743 : Int) * 1446370555210134805000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G021082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082P04LogValue.lo) - (1 : Rat))) = N3.frac (-2403486796474063679278057818815743) (3180602487052744394355884687360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (289274111042026961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4969691386019913116181069824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (226912629505000000 : Int) * (1133625892759 : Int) * (4969691386019913116181069824 : Int) = (4019281753139028582098359375 : Int) * 289274111042026961 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G021082Y * q11EdgeS004G021082P04AtanValue.lo) = N3.frac (4019281753139028582098359375) (4969691386019913116181069824) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (3180602487052744394355884687360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4969691386019913116181069824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (3180602487052744394355884687360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2403486796474063679278057818815743 : Int) * 4969691386019913116181069824 + (4019281753139028582098359375 : Int) * 3180602487052744394355884687360000) * (3180602487052744394355884687360000 : Int) = (168853525534914613264892181184257 : Int) * 3180602487052744394355884687360000 * 4969691386019913116181069824 := rfl
  have hBridge57 : ((q11EdgeS004G021082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G021082Y * q11EdgeS004G021082P04AtanValue.lo)) = N3.frac (168853525534914613264892181184257) (3180602487052744394355884687360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((929840047317 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1269183208235 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082P04LogValue.hi) - (1 : Rat)) = N3.frac (-1269183208235) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1446370555210134805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (636120497410548878871176937472000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1893727226199836648539 : Int) * (-1269183208235 : Int) * (636120497410548878871176937472000 : Int) = (-480697359294055244965131629103733 : Int) * 1446370555210134805000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G021082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082P04LogValue.hi) - (1 : Rat))) = N3.frac (-480697359294055244965131629103733) (636120497410548878871176937472000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (289274111042026961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4969691386019913116181069824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (226912629505000000 : Int) * (1133625892761 : Int) * (4969691386019913116181069824 : Int) = (4019281753146119601770390625 : Int) * 289274111042026961 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G021082Y * q11EdgeS004G021082P04AtanValue.hi) = N3.frac (4019281753146119601770390625) (4969691386019913116181069824) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (636120497410548878871176937472000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4969691386019913116181069824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (636120497410548878871176937472000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-480697359294055244965131629103733 : Int) * 4969691386019913116181069824 + (4019281753146119601770390625 : Int) * 636120497410548878871176937472000) * (636120497410548878871176937472000 : Int) = (33770705108648064061478370896267 : Int) * 636120497410548878871176937472000 * 4969691386019913116181069824 := rfl
  have hBridge77 : ((q11EdgeS004G021082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G021082Y * q11EdgeS004G021082P04AtanValue.hi)) = N3.frac (33770705108648064061478370896267) (636120497410548878871176937472000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (3180602487052744394355884687360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (58371461216 : Int) * 3180602487052744394355884687360000 ≤ (168853525534914613264892181184257 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 97935990545191677435008025362432 rfl
  have hInt80 : (168853525534914613264892181184257 : Int) * 1099511627776 < ((58371461216 : Int)+1) * 3180602487052744394355884687360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3082666496507552716920876661997567 rfl
  have hBridge81 : (rdn ((q11EdgeS004G021082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G021082Y * q11EdgeS004G021082P04AtanValue.lo))) = N3.frac (58371461216) 1099511627776 := root129_rdn_cert (58371461216 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (636120497410548878871176937472000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((58371461219 : Int)-1) * 636120497410548878871176937472000 < (33770705108648064061478370896267 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 578188543824925097508334251016191 rfl
  have hInt84 : (33770705108648064061478370896267 : Int) * 1099511627776 ≤ (58371461219 : Int) * 636120497410548878871176937472000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 57931953585623781362842686455808 rfl
  have hBridge85 : (rup ((q11EdgeS004G021082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G021082Y * q11EdgeS004G021082P04AtanValue.hi))) = N3.frac (58371461219) 1099511627776 := root129_rup_cert (58371461219 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G021082P04.g.lo = N3.frac (1824108163) (34359738368) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (58371461216 : Int) * 34359738368 = (1824108163 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G021082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G021082Y * q11EdgeS004G021082P04AtanValue.lo))) = q11EdgeS004G021082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G021082P04.g.hi = N3.frac (58371461219) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (58371461219 : Int) * 1099511627776 = (58371461219 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G021082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G021082Y * q11EdgeS004G021082P04AtanValue.hi))) = q11EdgeS004G021082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G021082P04.l.lo = N3.frac (929840047315) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (929840047315 : Int) * 2199023255552 = (929840047315 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082P04LogValue.lo) = q11EdgeS004G021082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G021082P04.l.hi = N3.frac (929840047317) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (929840047317 : Int) * 2199023255552 = (929840047317 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082P04LogValue.hi) = q11EdgeS004G021082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G021082P04.a.lo = N3.frac (1133625892759) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1133625892759 : Int) * 1099511627776 = (1133625892759 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G021082P04AtanValue.lo = q11EdgeS004G021082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G021082P04.a.hi = N3.frac (1133625892761) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1133625892761 : Int) * 1099511627776 = (1133625892761 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G021082P04AtanValue.hi = q11EdgeS004G021082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G021082P04_exact : edge (q11EdgeS004G021082X - pinnedEdge 4) q11EdgeS004G021082Y = q11EdgeS004G021082P04 := by
  rw [q11EdgeS004G021082P04U_exact]
  exact q11EdgeS004G021082P04AtU_exact

end Li2Lean.P0.Q11Data
end
