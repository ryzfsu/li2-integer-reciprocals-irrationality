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
def q11EdgeS004G021082E0U : Rat := ((2978505142607437752289 : Rat) / 1446370555210134805000)
def q11EdgeS004G021082E0LogArgument : Rat := ((10158726420260788015270023162981912524739521 : Rat) / 2091987782978873614109490186272388025000000)
def q11EdgeS004G021082E0AtanArgument : Rat := ((2978505142607437752289 : Rat) / 1134563147525000000000)
theorem q11EdgeS004G021082E0U_exact : q11EdgeS004G021082X = q11EdgeS004G021082E0U := by
  have hBridge1 : q11EdgeS004G021082X = N3.frac (2978505142607437752289) (1446370555210134805000) := rfl
  have hBridge2 : q11EdgeS004G021082E0U = N3.frac (2978505142607437752289) (1446370555210134805000) := rfl
  have hInt3 : (1446370555210134805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1446370555210134805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2978505142607437752289 : Int) * 1446370555210134805000 = (2978505142607437752289 : Int) * 1446370555210134805000 := rfl
  have hBridge6 : q11EdgeS004G021082X = q11EdgeS004G021082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS004G021082E0LogArgument_exact : q11EdgeS004G021082E0U ^ 2 + q11EdgeS004G021082Y ^ 2 = q11EdgeS004G021082E0LogArgument := by
  have hBridge1 : q11EdgeS004G021082E0U = N3.frac (2978505142607437752289) (1446370555210134805000) := rfl
  have hInt2 : (1446370555210134805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1446370555210134805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2091987782978873614109490186272388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2978505142607437752289 : Int) * (2978505142607437752289 : Int) * (2091987782978873614109490186272388025000000 : Int) = (8871492884538953101644398162981912524739521 : Int) * 1446370555210134805000 * 1446370555210134805000 := rfl
  have hBridge6 : (q11EdgeS004G021082E0U * q11EdgeS004G021082E0U) = N3.frac (8871492884538953101644398162981912524739521) (2091987782978873614109490186272388025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082E0U ^ 2) = (q11EdgeS004G021082E0U * q11EdgeS004G021082E0U) := pow_two q11EdgeS004G021082E0U
  have hBridge8 : (q11EdgeS004G021082E0U ^ 2) = N3.frac (8871492884538953101644398162981912524739521) (2091987782978873614109490186272388025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((8871492884538953101644398162981912524739521 : Int) * 83679511319154944564379607450895521 + (51489341428873396545025000000000000 : Int) * 2091987782978873614109490186272388025000000) * (2091987782978873614109490186272388025000000 : Int) = (10158726420260788015270023162981912524739521 : Int) * 2091987782978873614109490186272388025000000 * 83679511319154944564379607450895521 := rfl
  have hBridge21 : ((q11EdgeS004G021082E0U ^ 2) + (q11EdgeS004G021082Y ^ 2)) = N3.frac (10158726420260788015270023162981912524739521) (2091987782978873614109490186272388025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G021082E0LogArgument = N3.frac (10158726420260788015270023162981912524739521) (2091987782978873614109490186272388025000000) := rfl
  have hInt23 : (2091987782978873614109490186272388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2091987782978873614109490186272388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10158726420260788015270023162981912524739521 : Int) * 2091987782978873614109490186272388025000000 = (10158726420260788015270023162981912524739521 : Int) * 2091987782978873614109490186272388025000000 := rfl
  have hBridge26 : ((q11EdgeS004G021082E0U ^ 2) + (q11EdgeS004G021082Y ^ 2)) = q11EdgeS004G021082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G021082E0AtanArgument_exact : q11EdgeS004G021082E0U / q11EdgeS004G021082Y = q11EdgeS004G021082E0AtanArgument := by
  have hBridge1 : q11EdgeS004G021082E0U = N3.frac (2978505142607437752289) (1446370555210134805000) := rfl
  have hBridge2 : q11EdgeS004G021082Y = N3.frac (226912629505000000) (289274111042026961) := rfl
  have hInt3 : (1446370555210134805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (289274111042026961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1134563147525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (226912629505000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2978505142607437752289 : Int) * 289274111042026961 * (1134563147525000000000 : Int) = (2978505142607437752289 : Int) * 1446370555210134805000 * (226912629505000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G021082E0U / q11EdgeS004G021082Y) = N3.frac (2978505142607437752289) (1134563147525000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G021082E0AtanArgument = N3.frac (2978505142607437752289) (1134563147525000000000) := rfl
  have hInt10 : (1134563147525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1134563147525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2978505142607437752289 : Int) * 1134563147525000000000 = (2978505142607437752289 : Int) * 1134563147525000000000 := rfl
  have hBridge13 : (q11EdgeS004G021082E0U / q11EdgeS004G021082Y) = q11EdgeS004G021082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G021082E0LogK : Int := 2
def q11EdgeS004G021082E0LogDown : Rat := ((1334811550209 : Rat) / 1099511627776)
def q11EdgeS004G021082E0LogUp : Rat := ((667405775105 : Rat) / 549755813888)
def q11EdgeS004G021082E0LogY : Rat := ((235299922433 : Rat) / 2434323177985)
theorem q11EdgeS004G021082E0LogK_exact : logRed q11EdgeS004G021082E0LogArgument = q11EdgeS004G021082E0LogK := by
  have hBridge1 : q11EdgeS004G021082E0LogArgument = N3.frac (10158726420260788015270023162981912524739521) (2091987782978873614109490186272388025000000) := rfl
  have hInt2 : (2091987782978873614109490186272388025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (785356527958314017548207480872416742642881 : Int) * 10158726420260788015270023162981912524739521 + (-3813703968449501514435257560641020270140386 : Int) * 2091987782978873614109490186272388025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G021082E0LogArgument.num = (10158726420260788015270023162981912524739521 : Int) ∧ q11EdgeS004G021082E0LogArgument.den = (2091987782978873614109490186272388025000000 : Nat) := N3.canonical hInt2 (785356527958314017548207480872416742642881) (-3813703968449501514435257560641020270140386) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 10158726420260788015270023162981912524739521 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (10158726420260788015270023162981912524739521 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 10158726420260788015270023162981912524739521 = 142 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 2091987782978873614109490186272388025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (2091987782978873614109490186272388025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 2091987782978873614109490186272388025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (2091987782978873614109490186272388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8367951131915494456437960745089552100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10158726420260788015270023162981912524739521 : Int) * 1 * (8367951131915494456437960745089552100000000 : Int) = (10158726420260788015270023162981912524739521 : Int) * 2091987782978873614109490186272388025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G021082E0LogArgument / pow2z (2 : Int)) = N3.frac (10158726420260788015270023162981912524739521) (8367951131915494456437960745089552100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (8367951131915494456437960745089552100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8367951131915494456437960745089552099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (10158726420260788015270023162981912524739521 : Int) * 3 ≤ (4 : Int) * 8367951131915494456437960745089552100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2995625266879613779941773491412470825781437 rfl
  have hBridge42 : (q11EdgeS004G021082E0LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (8367951131915494456437960745089552100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8367951131915494456437960745089552099999999 rfl
  have hInt45 : (2 : Int) * 8367951131915494456437960745089552100000000 ≤ (10158726420260788015270023162981912524739521 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13740276996951375132934147998766633374218563 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G021082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (142 : Int) - 140 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G021082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G021082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 10158726420260788015270023162981912524739521 : Int) - (Nat.log2 2091987782978873614109490186272388025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G021082E0LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G021082E0LogDown_exact : rdn (q11EdgeS004G021082E0LogArgument / pow2z q11EdgeS004G021082E0LogK) = q11EdgeS004G021082E0LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G021082E0LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G021082E0LogK]
  have hBridge8 : pow2z q11EdgeS004G021082E0LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082E0LogArgument = N3.frac (10158726420260788015270023162981912524739521) (2091987782978873614109490186272388025000000) := rfl
  have hInt10 : (2091987782978873614109490186272388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8367951131915494456437960745089552100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10158726420260788015270023162981912524739521 : Int) * 1 * (8367951131915494456437960745089552100000000 : Int) = (10158726420260788015270023162981912524739521 : Int) * 2091987782978873614109490186272388025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G021082E0LogArgument / pow2z q11EdgeS004G021082E0LogK) = N3.frac (10158726420260788015270023162981912524739521) (8367951131915494456437960745089552100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (8367951131915494456437960745089552100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1334811550209 : Int) * 8367951131915494456437960745089552100000000 ≤ (10158726420260788015270023162981912524739521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6719086109315309719793062991521216208535296 rfl
  have hInt18 : (10158726420260788015270023162981912524739521 : Int) * 1099511627776 < ((1334811550209 : Int)+1) * 8367951131915494456437960745089552100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1648865022600184736644897753568335891464703 rfl
  have hBridge19 : (rdn (q11EdgeS004G021082E0LogArgument / pow2z q11EdgeS004G021082E0LogK)) = N3.frac (1334811550209) 1099511627776 := root129_rdn_cert (1334811550209 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G021082E0LogDown = N3.frac (1334811550209) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1334811550209 : Int) * 1099511627776 = (1334811550209 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G021082E0LogArgument / pow2z q11EdgeS004G021082E0LogK)) = q11EdgeS004G021082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G021082E0LogUp_exact : rup (q11EdgeS004G021082E0LogArgument / pow2z q11EdgeS004G021082E0LogK) = q11EdgeS004G021082E0LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G021082E0LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G021082E0LogK]
  have hBridge8 : pow2z q11EdgeS004G021082E0LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082E0LogArgument = N3.frac (10158726420260788015270023162981912524739521) (2091987782978873614109490186272388025000000) := rfl
  have hInt10 : (2091987782978873614109490186272388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8367951131915494456437960745089552100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10158726420260788015270023162981912524739521 : Int) * 1 * (8367951131915494456437960745089552100000000 : Int) = (10158726420260788015270023162981912524739521 : Int) * 2091987782978873614109490186272388025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G021082E0LogArgument / pow2z q11EdgeS004G021082E0LogK) = N3.frac (10158726420260788015270023162981912524739521) (8367951131915494456437960745089552100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (8367951131915494456437960745089552100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1334811550210 : Int)-1) * 8367951131915494456437960745089552100000000 < (10158726420260788015270023162981912524739521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6719086109315309719793062991521216208535295 rfl
  have hInt18 : (10158726420260788015270023162981912524739521 : Int) * 1099511627776 ≤ (1334811550210 : Int) * 8367951131915494456437960745089552100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1648865022600184736644897753568335891464704 rfl
  have hBridge19 : (rup (q11EdgeS004G021082E0LogArgument / pow2z q11EdgeS004G021082E0LogK)) = N3.frac (1334811550210) 1099511627776 := root129_rup_cert (1334811550210 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G021082E0LogUp = N3.frac (667405775105) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1334811550210 : Int) * 549755813888 = (667405775105 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G021082E0LogArgument / pow2z q11EdgeS004G021082E0LogK)) = q11EdgeS004G021082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G021082E0LogY_exact : logCoordinate q11EdgeS004G021082E0LogDown = q11EdgeS004G021082E0LogY := by
  have hBridge1 : q11EdgeS004G021082E0LogDown = N3.frac (1334811550209) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1334811550209 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (235299922433 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G021082E0LogDown - (1 : Rat)) = N3.frac (235299922433) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1334811550209 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2434323177985 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G021082E0LogDown + (1 : Rat)) = N3.frac (2434323177985) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2434323177985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2434323177985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (235299922433 : Int) * 1099511627776 * (2434323177985 : Int) = (235299922433 : Int) * 1099511627776 * (2434323177985 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G021082E0LogDown - (1 : Rat)) / (q11EdgeS004G021082E0LogDown + (1 : Rat))) = N3.frac (235299922433) (2434323177985) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G021082E0LogDown = ((q11EdgeS004G021082E0LogDown - (1 : Rat)) / (q11EdgeS004G021082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G021082E0LogDown = N3.frac (235299922433) (2434323177985) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G021082E0LogY = N3.frac (235299922433) (2434323177985) := rfl
  have hInt23 : (2434323177985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2434323177985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (235299922433 : Int) * 2434323177985 = (235299922433 : Int) * 2434323177985 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G021082E0LogDown = q11EdgeS004G021082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G021082E0LogH0 : Rat := ((5080115938737601606135262366174059408101587912937031628286524672566970915460189995049092523602142208327925264787865715123231612 : Rat) / 5064255124827531405811404144588124932517942119667459823791739315786345804355587042701193839071010988403791936004013251533203125)
def q11EdgeS004G021082E0LogH1 : Rat := ((286471816361925518569881806275280702088319340860426064764553907592059727877489481742661301682587818183 : Rat) / 854592560701597369202445642518293541149156654790652855092102905455939775970798898973359573902333203125)
def q11EdgeS004G021082E0LogH2 : Rat := ((29036374454265075793071420795864802242523228629976237700148127982872749205472 : Rat) / 144212411658740335691033189193526181373376982010730822357426969172519981203125)
def q11EdgeS004G021082E0LogH3 : Rat := ((3502003669587888471964127105595039721707298115549423 : Rat) / 24335830467978835278129091179361793027144714456083125)
def q11EdgeS004G021082E0LogH4 : Rat := ((65683517165097672225017876 : Rat) / 586667004152624008877362275)
def q11EdgeS004G021082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G021082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G021082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G021082E0LogP1 : Rat := ((55366053496975816639489 : Rat) / 5925929334874989988660225)
def q11EdgeS004G021082E0LogP2 : Rat := ((3065399879829988054545422058320991604994181121 : Rat) / 35116638481931941238281516853335920674090497050625)
def q11EdgeS004G021082E0LogP3 : Rat := ((169719093736290358222428487018931979726334696111650851346893626887169 : Rat) / 208098718122280426682587574593832873554656539698024274686041802557748890625)
def q11EdgeS004G021082E0LogP4 : Rat := ((9396676423261705205638844525850291720104871088896990025580991368557874438381012269352816641 : Rat) / 1233178298270703274462403524557422137300370353233265303163207655780576877302740113958671823812890625)
def q11EdgeS004G021082E0LogP5 : Rat := ((520256889544078942433294700236004281221148326694677578074322589578739123669517341026290180038350970175517416936449 : Rat) / 7307727452853580672166528347169011446634837113517258042989522822202519198204310306928129637909106765373437137090928212890625)
def q11EdgeS004G021082E0LogP6 : Rat := ((28804570778667713106434801759742883578305817775234641515527476943756565322557502311582254840369696420246782248440988036572419356656834561 : Rat) / 43305076484136324073231437141087658659167376174976346700891951932852612755094548685159164185682135447792464659005473512327374786835637493418212890625)
theorem q11EdgeS004G021082E0LogH6_exact : hsum (q11EdgeS004G021082E0LogY ^ 2) 6 0 = q11EdgeS004G021082E0LogH6 := by
  have hBridge1 : q11EdgeS004G021082E0LogY = N3.frac (235299922433) (2434323177985) := rfl
  have hInt2 : (2434323177985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2434323177985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5925929334874989988660225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (235299922433 : Int) * (235299922433 : Int) * (5925929334874989988660225 : Int) = (55366053496975816639489 : Int) * 2434323177985 * 2434323177985 := rfl
  have hBridge6 : (q11EdgeS004G021082E0LogY * q11EdgeS004G021082E0LogY) = N3.frac (55366053496975816639489) (5925929334874989988660225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082E0LogY ^ 2) = (q11EdgeS004G021082E0LogY * q11EdgeS004G021082E0LogY) := pow_two q11EdgeS004G021082E0LogY
  have hBridge8 : (q11EdgeS004G021082E0LogY ^ 2) = N3.frac (55366053496975816639489) (5925929334874989988660225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G021082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G021082E0LogH5_exact : hsum (q11EdgeS004G021082E0LogY ^ 2) 5 1 = q11EdgeS004G021082E0LogH5 := by
  have hBridge1 : q11EdgeS004G021082E0LogY = N3.frac (235299922433) (2434323177985) := rfl
  have hInt2 : (2434323177985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2434323177985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5925929334874989988660225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (235299922433 : Int) * (235299922433 : Int) * (5925929334874989988660225 : Int) = (55366053496975816639489 : Int) * 2434323177985 * 2434323177985 := rfl
  have hBridge6 : (q11EdgeS004G021082E0LogY * q11EdgeS004G021082E0LogY) = N3.frac (55366053496975816639489) (5925929334874989988660225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082E0LogY ^ 2) = (q11EdgeS004G021082E0LogY * q11EdgeS004G021082E0LogY) := pow_two q11EdgeS004G021082E0LogY
  have hBridge8 : (q11EdgeS004G021082E0LogY ^ 2) = N3.frac (55366053496975816639489) (5925929334874989988660225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G021082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5925929334874989988660225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (55366053496975816639489 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5925929334874989988660225 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G021082E0LogY ^ 2) * q11EdgeS004G021082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G021082E0LogY ^ 2) * q11EdgeS004G021082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G021082E0LogY ^ 2) * q11EdgeS004G021082E0LogH6)) = q11EdgeS004G021082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G021082E0LogY ^ 2) 5 0 q11EdgeS004G021082E0LogH6 q11EdgeS004G021082E0LogH5 q11EdgeS004G021082E0LogH6_exact hBridge32
theorem q11EdgeS004G021082E0LogH4_exact : hsum (q11EdgeS004G021082E0LogY ^ 2) 4 2 = q11EdgeS004G021082E0LogH4 := by
  have hBridge1 : q11EdgeS004G021082E0LogY = N3.frac (235299922433) (2434323177985) := rfl
  have hInt2 : (2434323177985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2434323177985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5925929334874989988660225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (235299922433 : Int) * (235299922433 : Int) * (5925929334874989988660225 : Int) = (55366053496975816639489 : Int) * 2434323177985 * 2434323177985 := rfl
  have hBridge6 : (q11EdgeS004G021082E0LogY * q11EdgeS004G021082E0LogY) = N3.frac (55366053496975816639489) (5925929334874989988660225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082E0LogY ^ 2) = (q11EdgeS004G021082E0LogY * q11EdgeS004G021082E0LogY) := pow_two q11EdgeS004G021082E0LogY
  have hBridge8 : (q11EdgeS004G021082E0LogY ^ 2) = N3.frac (55366053496975816639489) (5925929334874989988660225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082E0LogH4 = N3.frac (65683517165097672225017876) (586667004152624008877362275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G021082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5925929334874989988660225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (65185222683624889875262475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (55366053496975816639489 : Int) * (1 : Int) * (65185222683624889875262475 : Int) = (55366053496975816639489 : Int) * 5925929334874989988660225 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G021082E0LogY ^ 2) * q11EdgeS004G021082E0LogH5) = N3.frac (55366053496975816639489) (65185222683624889875262475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (65185222683624889875262475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (586667004152624008877362275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 65185222683624889875262475 + (55366053496975816639489 : Int) * 9) * (586667004152624008877362275 : Int) = (65683517165097672225017876 : Int) * 9 * 65185222683624889875262475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G021082E0LogY ^ 2) * q11EdgeS004G021082E0LogH5)) = N3.frac (65683517165097672225017876) (586667004152624008877362275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (586667004152624008877362275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (586667004152624008877362275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (65683517165097672225017876 : Int) * 586667004152624008877362275 = (65683517165097672225017876 : Int) * 586667004152624008877362275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G021082E0LogY ^ 2) * q11EdgeS004G021082E0LogH5)) = q11EdgeS004G021082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G021082E0LogY ^ 2) 4 1 q11EdgeS004G021082E0LogH5 q11EdgeS004G021082E0LogH4 q11EdgeS004G021082E0LogH5_exact hBridge32
theorem q11EdgeS004G021082E0LogH3_exact : hsum (q11EdgeS004G021082E0LogY ^ 2) 3 3 = q11EdgeS004G021082E0LogH3 := by
  have hBridge1 : q11EdgeS004G021082E0LogY = N3.frac (235299922433) (2434323177985) := rfl
  have hInt2 : (2434323177985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2434323177985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5925929334874989988660225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (235299922433 : Int) * (235299922433 : Int) * (5925929334874989988660225 : Int) = (55366053496975816639489 : Int) * 2434323177985 * 2434323177985 := rfl
  have hBridge6 : (q11EdgeS004G021082E0LogY * q11EdgeS004G021082E0LogY) = N3.frac (55366053496975816639489) (5925929334874989988660225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082E0LogY ^ 2) = (q11EdgeS004G021082E0LogY * q11EdgeS004G021082E0LogY) := pow_two q11EdgeS004G021082E0LogY
  have hBridge8 : (q11EdgeS004G021082E0LogY ^ 2) = N3.frac (55366053496975816639489) (5925929334874989988660225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082E0LogH3 = N3.frac (3502003669587888471964127105595039721707298115549423) (24335830467978835278129091179361793027144714456083125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G021082E0LogH4 = N3.frac (65683517165097672225017876) (586667004152624008877362275) := rfl
  have hInt19 : (5925929334874989988660225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (586667004152624008877362275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3476547209711262182589870168480256146734959208011875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (55366053496975816639489 : Int) * (65683517165097672225017876 : Int) * (3476547209711262182589870168480256146734959208011875 : Int) = (3636637125232327053465276730683367853191272505364 : Int) * 5925929334874989988660225 * 586667004152624008877362275 := rfl
  have hBridge23 : ((q11EdgeS004G021082E0LogY ^ 2) * q11EdgeS004G021082E0LogH4) = N3.frac (3636637125232327053465276730683367853191272505364) (3476547209711262182589870168480256146734959208011875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3476547209711262182589870168480256146734959208011875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (24335830467978835278129091179361793027144714456083125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3476547209711262182589870168480256146734959208011875 + (3636637125232327053465276730683367853191272505364 : Int) * 7) * (24335830467978835278129091179361793027144714456083125 : Int) = (3502003669587888471964127105595039721707298115549423 : Int) * 7 * 3476547209711262182589870168480256146734959208011875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G021082E0LogY ^ 2) * q11EdgeS004G021082E0LogH4)) = N3.frac (3502003669587888471964127105595039721707298115549423) (24335830467978835278129091179361793027144714456083125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (24335830467978835278129091179361793027144714456083125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24335830467978835278129091179361793027144714456083125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3502003669587888471964127105595039721707298115549423 : Int) * 24335830467978835278129091179361793027144714456083125 = (3502003669587888471964127105595039721707298115549423 : Int) * 24335830467978835278129091179361793027144714456083125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G021082E0LogY ^ 2) * q11EdgeS004G021082E0LogH4)) = q11EdgeS004G021082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G021082E0LogY ^ 2) 3 2 q11EdgeS004G021082E0LogH4 q11EdgeS004G021082E0LogH3 q11EdgeS004G021082E0LogH4_exact hBridge32
theorem q11EdgeS004G021082E0LogH2_exact : hsum (q11EdgeS004G021082E0LogY ^ 2) 2 4 = q11EdgeS004G021082E0LogH2 := by
  have hBridge1 : q11EdgeS004G021082E0LogY = N3.frac (235299922433) (2434323177985) := rfl
  have hInt2 : (2434323177985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2434323177985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5925929334874989988660225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (235299922433 : Int) * (235299922433 : Int) * (5925929334874989988660225 : Int) = (55366053496975816639489 : Int) * 2434323177985 * 2434323177985 := rfl
  have hBridge6 : (q11EdgeS004G021082E0LogY * q11EdgeS004G021082E0LogY) = N3.frac (55366053496975816639489) (5925929334874989988660225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082E0LogY ^ 2) = (q11EdgeS004G021082E0LogY * q11EdgeS004G021082E0LogY) := pow_two q11EdgeS004G021082E0LogY
  have hBridge8 : (q11EdgeS004G021082E0LogY ^ 2) = N3.frac (55366053496975816639489) (5925929334874989988660225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082E0LogH2 = N3.frac (29036374454265075793071420795864802242523228629976237700148127982872749205472) (144212411658740335691033189193526181373376982010730822357426969172519981203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G021082E0LogH3 = N3.frac (3502003669587888471964127105595039721707298115549423) (24335830467978835278129091179361793027144714456083125) := rfl
  have hInt19 : (5925929334874989988660225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24335830467978835278129091179361793027144714456083125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (144212411658740335691033189193526181373376982010730822357426969172519981203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (55366053496975816639489 : Int) * (3502003669587888471964127105595039721707298115549423 : Int) * (144212411658740335691033189193526181373376982010730822357426969172519981203125 : Int) = (193892122517008654864782957159565967847832227830073228662734148368752964847 : Int) * 5925929334874989988660225 * 24335830467978835278129091179361793027144714456083125 := rfl
  have hBridge23 : ((q11EdgeS004G021082E0LogY ^ 2) * q11EdgeS004G021082E0LogH3) = N3.frac (193892122517008654864782957159565967847832227830073228662734148368752964847) (144212411658740335691033189193526181373376982010730822357426969172519981203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (144212411658740335691033189193526181373376982010730822357426969172519981203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (144212411658740335691033189193526181373376982010730822357426969172519981203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 144212411658740335691033189193526181373376982010730822357426969172519981203125 + (193892122517008654864782957159565967847832227830073228662734148368752964847 : Int) * 5) * (144212411658740335691033189193526181373376982010730822357426969172519981203125 : Int) = (29036374454265075793071420795864802242523228629976237700148127982872749205472 : Int) * 5 * 144212411658740335691033189193526181373376982010730822357426969172519981203125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G021082E0LogY ^ 2) * q11EdgeS004G021082E0LogH3)) = N3.frac (29036374454265075793071420795864802242523228629976237700148127982872749205472) (144212411658740335691033189193526181373376982010730822357426969172519981203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (144212411658740335691033189193526181373376982010730822357426969172519981203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (144212411658740335691033189193526181373376982010730822357426969172519981203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (29036374454265075793071420795864802242523228629976237700148127982872749205472 : Int) * 144212411658740335691033189193526181373376982010730822357426969172519981203125 = (29036374454265075793071420795864802242523228629976237700148127982872749205472 : Int) * 144212411658740335691033189193526181373376982010730822357426969172519981203125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G021082E0LogY ^ 2) * q11EdgeS004G021082E0LogH3)) = q11EdgeS004G021082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G021082E0LogY ^ 2) 2 3 q11EdgeS004G021082E0LogH3 q11EdgeS004G021082E0LogH2 q11EdgeS004G021082E0LogH3_exact hBridge32
theorem q11EdgeS004G021082E0LogH1_exact : hsum (q11EdgeS004G021082E0LogY ^ 2) 1 5 = q11EdgeS004G021082E0LogH1 := by
  have hBridge1 : q11EdgeS004G021082E0LogY = N3.frac (235299922433) (2434323177985) := rfl
  have hInt2 : (2434323177985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2434323177985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5925929334874989988660225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (235299922433 : Int) * (235299922433 : Int) * (5925929334874989988660225 : Int) = (55366053496975816639489 : Int) * 2434323177985 * 2434323177985 := rfl
  have hBridge6 : (q11EdgeS004G021082E0LogY * q11EdgeS004G021082E0LogY) = N3.frac (55366053496975816639489) (5925929334874989988660225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082E0LogY ^ 2) = (q11EdgeS004G021082E0LogY * q11EdgeS004G021082E0LogY) := pow_two q11EdgeS004G021082E0LogY
  have hBridge8 : (q11EdgeS004G021082E0LogY ^ 2) = N3.frac (55366053496975816639489) (5925929334874989988660225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082E0LogH1 = N3.frac (286471816361925518569881806275280702088319340860426064764553907592059727877489481742661301682587818183) (854592560701597369202445642518293541149156654790652855092102905455939775970798898973359573902333203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G021082E0LogH2 = N3.frac (29036374454265075793071420795864802242523228629976237700148127982872749205472) (144212411658740335691033189193526181373376982010730822357426969172519981203125) := rfl
  have hInt19 : (5925929334874989988660225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (144212411658740335691033189193526181373376982010730822357426969172519981203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (854592560701597369202445642518293541149156654790652855092102905455939775970798898973359573902333203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (55366053496975816639489 : Int) * (29036374454265075793071420795864802242523228629976237700148127982872749205472 : Int) * (854592560701597369202445642518293541149156654790652855092102905455939775970798898973359573902333203125 : Int) = (1607629461393062169066592102516188371933789263541779733852939106746469220556515418208110381810083808 : Int) * 5925929334874989988660225 * 144212411658740335691033189193526181373376982010730822357426969172519981203125 := rfl
  have hBridge23 : ((q11EdgeS004G021082E0LogY ^ 2) * q11EdgeS004G021082E0LogH2) = N3.frac (1607629461393062169066592102516188371933789263541779733852939106746469220556515418208110381810083808) (854592560701597369202445642518293541149156654790652855092102905455939775970798898973359573902333203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (854592560701597369202445642518293541149156654790652855092102905455939775970798898973359573902333203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (854592560701597369202445642518293541149156654790652855092102905455939775970798898973359573902333203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 854592560701597369202445642518293541149156654790652855092102905455939775970798898973359573902333203125 + (1607629461393062169066592102516188371933789263541779733852939106746469220556515418208110381810083808 : Int) * 3) * (854592560701597369202445642518293541149156654790652855092102905455939775970798898973359573902333203125 : Int) = (286471816361925518569881806275280702088319340860426064764553907592059727877489481742661301682587818183 : Int) * 3 * 854592560701597369202445642518293541149156654790652855092102905455939775970798898973359573902333203125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G021082E0LogY ^ 2) * q11EdgeS004G021082E0LogH2)) = N3.frac (286471816361925518569881806275280702088319340860426064764553907592059727877489481742661301682587818183) (854592560701597369202445642518293541149156654790652855092102905455939775970798898973359573902333203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (854592560701597369202445642518293541149156654790652855092102905455939775970798898973359573902333203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (854592560701597369202445642518293541149156654790652855092102905455939775970798898973359573902333203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (286471816361925518569881806275280702088319340860426064764553907592059727877489481742661301682587818183 : Int) * 854592560701597369202445642518293541149156654790652855092102905455939775970798898973359573902333203125 = (286471816361925518569881806275280702088319340860426064764553907592059727877489481742661301682587818183 : Int) * 854592560701597369202445642518293541149156654790652855092102905455939775970798898973359573902333203125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G021082E0LogY ^ 2) * q11EdgeS004G021082E0LogH2)) = q11EdgeS004G021082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G021082E0LogY ^ 2) 1 4 q11EdgeS004G021082E0LogH2 q11EdgeS004G021082E0LogH1 q11EdgeS004G021082E0LogH2_exact hBridge32
theorem q11EdgeS004G021082E0LogH0_exact : hsum (q11EdgeS004G021082E0LogY ^ 2) 0 6 = q11EdgeS004G021082E0LogH0 := by
  have hBridge1 : q11EdgeS004G021082E0LogY = N3.frac (235299922433) (2434323177985) := rfl
  have hInt2 : (2434323177985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2434323177985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5925929334874989988660225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (235299922433 : Int) * (235299922433 : Int) * (5925929334874989988660225 : Int) = (55366053496975816639489 : Int) * 2434323177985 * 2434323177985 := rfl
  have hBridge6 : (q11EdgeS004G021082E0LogY * q11EdgeS004G021082E0LogY) = N3.frac (55366053496975816639489) (5925929334874989988660225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082E0LogY ^ 2) = (q11EdgeS004G021082E0LogY * q11EdgeS004G021082E0LogY) := pow_two q11EdgeS004G021082E0LogY
  have hBridge8 : (q11EdgeS004G021082E0LogY ^ 2) = N3.frac (55366053496975816639489) (5925929334874989988660225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082E0LogH0 = N3.frac (5080115938737601606135262366174059408101587912937031628286524672566970915460189995049092523602142208327925264787865715123231612) (5064255124827531405811404144588124932517942119667459823791739315786345804355587042701193839071010988403791936004013251533203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G021082E0LogH1 = N3.frac (286471816361925518569881806275280702088319340860426064764553907592059727877489481742661301682587818183) (854592560701597369202445642518293541149156654790652855092102905455939775970798898973359573902333203125) := rfl
  have hInt19 : (5925929334874989988660225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (854592560701597369202445642518293541149156654790652855092102905455939775970798898973359573902333203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5064255124827531405811404144588124932517942119667459823791739315786345804355587042701193839071010988403791936004013251533203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (55366053496975816639489 : Int) * (286471816361925518569881806275280702088319340860426064764553907592059727877489481742661301682587818183 : Int) * (5064255124827531405811404144588124932517942119667459823791739315786345804355587042701193839071010988403791936004013251533203125 : Int) = (15860813910070200323858221585934475583645793269571804494785356780625111104602952347898684531131219924133328783852463590028487 : Int) * 5925929334874989988660225 * 854592560701597369202445642518293541149156654790652855092102905455939775970798898973359573902333203125 := rfl
  have hBridge23 : ((q11EdgeS004G021082E0LogY ^ 2) * q11EdgeS004G021082E0LogH1) = N3.frac (15860813910070200323858221585934475583645793269571804494785356780625111104602952347898684531131219924133328783852463590028487) (5064255124827531405811404144588124932517942119667459823791739315786345804355587042701193839071010988403791936004013251533203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5064255124827531405811404144588124932517942119667459823791739315786345804355587042701193839071010988403791936004013251533203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5064255124827531405811404144588124932517942119667459823791739315786345804355587042701193839071010988403791936004013251533203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5064255124827531405811404144588124932517942119667459823791739315786345804355587042701193839071010988403791936004013251533203125 + (15860813910070200323858221585934475583645793269571804494785356780625111104602952347898684531131219924133328783852463590028487 : Int) * 1) * (5064255124827531405811404144588124932517942119667459823791739315786345804355587042701193839071010988403791936004013251533203125 : Int) = (5080115938737601606135262366174059408101587912937031628286524672566970915460189995049092523602142208327925264787865715123231612 : Int) * 1 * 5064255124827531405811404144588124932517942119667459823791739315786345804355587042701193839071010988403791936004013251533203125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G021082E0LogY ^ 2) * q11EdgeS004G021082E0LogH1)) = N3.frac (5080115938737601606135262366174059408101587912937031628286524672566970915460189995049092523602142208327925264787865715123231612) (5064255124827531405811404144588124932517942119667459823791739315786345804355587042701193839071010988403791936004013251533203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5064255124827531405811404144588124932517942119667459823791739315786345804355587042701193839071010988403791936004013251533203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5064255124827531405811404144588124932517942119667459823791739315786345804355587042701193839071010988403791936004013251533203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5080115938737601606135262366174059408101587912937031628286524672566970915460189995049092523602142208327925264787865715123231612 : Int) * 5064255124827531405811404144588124932517942119667459823791739315786345804355587042701193839071010988403791936004013251533203125 = (5080115938737601606135262366174059408101587912937031628286524672566970915460189995049092523602142208327925264787865715123231612 : Int) * 5064255124827531405811404144588124932517942119667459823791739315786345804355587042701193839071010988403791936004013251533203125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G021082E0LogY ^ 2) * q11EdgeS004G021082E0LogH1)) = q11EdgeS004G021082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G021082E0LogY ^ 2) 0 5 q11EdgeS004G021082E0LogH1 q11EdgeS004G021082E0LogH0 q11EdgeS004G021082E0LogH1_exact hBridge32
theorem q11EdgeS004G021082E0LogP0_exact : (q11EdgeS004G021082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G021082E0LogP0 := by
  have hBridge1 : q11EdgeS004G021082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G021082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G021082E0LogP1_exact : (q11EdgeS004G021082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G021082E0LogP1 := by
  have hBridge1 : q11EdgeS004G021082E0LogP1 = N3.frac (55366053496975816639489) (5925929334874989988660225) := rfl
  have hBridge2 : q11EdgeS004G021082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G021082E0LogY = N3.frac (235299922433) (2434323177985) := rfl
  have hInt4 : (2434323177985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2434323177985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5925929334874989988660225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (235299922433 : Int) * (235299922433 : Int) * (5925929334874989988660225 : Int) = (55366053496975816639489 : Int) * 2434323177985 * 2434323177985 := rfl
  have hBridge8 : (q11EdgeS004G021082E0LogY * q11EdgeS004G021082E0LogY) = N3.frac (55366053496975816639489) (5925929334874989988660225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082E0LogY ^ 2) = (q11EdgeS004G021082E0LogY * q11EdgeS004G021082E0LogY) := pow_two q11EdgeS004G021082E0LogY
  have hBridge10 : (q11EdgeS004G021082E0LogY ^ 2) = N3.frac (55366053496975816639489) (5925929334874989988660225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5925929334874989988660225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5925929334874989988660225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (55366053496975816639489 : Int) * (5925929334874989988660225 : Int) = (55366053496975816639489 : Int) * 1 * 5925929334874989988660225 := rfl
  have hBridge15 : (q11EdgeS004G021082E0LogP0 * (q11EdgeS004G021082E0LogY ^ 2)) = N3.frac (55366053496975816639489) (5925929334874989988660225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5925929334874989988660225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5925929334874989988660225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (55366053496975816639489 : Int) * 5925929334874989988660225 = (55366053496975816639489 : Int) * 5925929334874989988660225 := rfl
  have hBridge19 : (q11EdgeS004G021082E0LogP0 * (q11EdgeS004G021082E0LogY ^ 2)) = q11EdgeS004G021082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082E0LogY ^ 2) 0 q11EdgeS004G021082E0LogP0 q11EdgeS004G021082E0LogP1 q11EdgeS004G021082E0LogP0_exact hBridge19
theorem q11EdgeS004G021082E0LogP2_exact : (q11EdgeS004G021082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G021082E0LogP2 := by
  have hBridge1 : q11EdgeS004G021082E0LogP2 = N3.frac (3065399879829988054545422058320991604994181121) (35116638481931941238281516853335920674090497050625) := rfl
  have hBridge2 : q11EdgeS004G021082E0LogP1 = N3.frac (55366053496975816639489) (5925929334874989988660225) := rfl
  have hBridge3 : q11EdgeS004G021082E0LogY = N3.frac (235299922433) (2434323177985) := rfl
  have hInt4 : (2434323177985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2434323177985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5925929334874989988660225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (235299922433 : Int) * (235299922433 : Int) * (5925929334874989988660225 : Int) = (55366053496975816639489 : Int) * 2434323177985 * 2434323177985 := rfl
  have hBridge8 : (q11EdgeS004G021082E0LogY * q11EdgeS004G021082E0LogY) = N3.frac (55366053496975816639489) (5925929334874989988660225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082E0LogY ^ 2) = (q11EdgeS004G021082E0LogY * q11EdgeS004G021082E0LogY) := pow_two q11EdgeS004G021082E0LogY
  have hBridge10 : (q11EdgeS004G021082E0LogY ^ 2) = N3.frac (55366053496975816639489) (5925929334874989988660225) := hBridge9.trans hBridge8
  have hInt11 : (5925929334874989988660225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5925929334874989988660225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (35116638481931941238281516853335920674090497050625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (55366053496975816639489 : Int) * (55366053496975816639489 : Int) * (35116638481931941238281516853335920674090497050625 : Int) = (3065399879829988054545422058320991604994181121 : Int) * 5925929334874989988660225 * 5925929334874989988660225 := rfl
  have hBridge15 : (q11EdgeS004G021082E0LogP1 * (q11EdgeS004G021082E0LogY ^ 2)) = N3.frac (3065399879829988054545422058320991604994181121) (35116638481931941238281516853335920674090497050625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (35116638481931941238281516853335920674090497050625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (35116638481931941238281516853335920674090497050625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3065399879829988054545422058320991604994181121 : Int) * 35116638481931941238281516853335920674090497050625 = (3065399879829988054545422058320991604994181121 : Int) * 35116638481931941238281516853335920674090497050625 := rfl
  have hBridge19 : (q11EdgeS004G021082E0LogP1 * (q11EdgeS004G021082E0LogY ^ 2)) = q11EdgeS004G021082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082E0LogY ^ 2) 1 q11EdgeS004G021082E0LogP1 q11EdgeS004G021082E0LogP2 q11EdgeS004G021082E0LogP1_exact hBridge19
theorem q11EdgeS004G021082E0LogP3_exact : (q11EdgeS004G021082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G021082E0LogP3 := by
  have hBridge1 : q11EdgeS004G021082E0LogP3 = N3.frac (169719093736290358222428487018931979726334696111650851346893626887169) (208098718122280426682587574593832873554656539698024274686041802557748890625) := rfl
  have hBridge2 : q11EdgeS004G021082E0LogP2 = N3.frac (3065399879829988054545422058320991604994181121) (35116638481931941238281516853335920674090497050625) := rfl
  have hBridge3 : q11EdgeS004G021082E0LogY = N3.frac (235299922433) (2434323177985) := rfl
  have hInt4 : (2434323177985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2434323177985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5925929334874989988660225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (235299922433 : Int) * (235299922433 : Int) * (5925929334874989988660225 : Int) = (55366053496975816639489 : Int) * 2434323177985 * 2434323177985 := rfl
  have hBridge8 : (q11EdgeS004G021082E0LogY * q11EdgeS004G021082E0LogY) = N3.frac (55366053496975816639489) (5925929334874989988660225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082E0LogY ^ 2) = (q11EdgeS004G021082E0LogY * q11EdgeS004G021082E0LogY) := pow_two q11EdgeS004G021082E0LogY
  have hBridge10 : (q11EdgeS004G021082E0LogY ^ 2) = N3.frac (55366053496975816639489) (5925929334874989988660225) := hBridge9.trans hBridge8
  have hInt11 : (35116638481931941238281516853335920674090497050625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5925929334874989988660225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (208098718122280426682587574593832873554656539698024274686041802557748890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3065399879829988054545422058320991604994181121 : Int) * (55366053496975816639489 : Int) * (208098718122280426682587574593832873554656539698024274686041802557748890625 : Int) = (169719093736290358222428487018931979726334696111650851346893626887169 : Int) * 35116638481931941238281516853335920674090497050625 * 5925929334874989988660225 := rfl
  have hBridge15 : (q11EdgeS004G021082E0LogP2 * (q11EdgeS004G021082E0LogY ^ 2)) = N3.frac (169719093736290358222428487018931979726334696111650851346893626887169) (208098718122280426682587574593832873554656539698024274686041802557748890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (208098718122280426682587574593832873554656539698024274686041802557748890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (208098718122280426682587574593832873554656539698024274686041802557748890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (169719093736290358222428487018931979726334696111650851346893626887169 : Int) * 208098718122280426682587574593832873554656539698024274686041802557748890625 = (169719093736290358222428487018931979726334696111650851346893626887169 : Int) * 208098718122280426682587574593832873554656539698024274686041802557748890625 := rfl
  have hBridge19 : (q11EdgeS004G021082E0LogP2 * (q11EdgeS004G021082E0LogY ^ 2)) = q11EdgeS004G021082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082E0LogY ^ 2) 2 q11EdgeS004G021082E0LogP2 q11EdgeS004G021082E0LogP3 q11EdgeS004G021082E0LogP2_exact hBridge19
theorem q11EdgeS004G021082E0LogP4_exact : (q11EdgeS004G021082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G021082E0LogP4 := by
  have hBridge1 : q11EdgeS004G021082E0LogP4 = N3.frac (9396676423261705205638844525850291720104871088896990025580991368557874438381012269352816641) (1233178298270703274462403524557422137300370353233265303163207655780576877302740113958671823812890625) := rfl
  have hBridge2 : q11EdgeS004G021082E0LogP3 = N3.frac (169719093736290358222428487018931979726334696111650851346893626887169) (208098718122280426682587574593832873554656539698024274686041802557748890625) := rfl
  have hBridge3 : q11EdgeS004G021082E0LogY = N3.frac (235299922433) (2434323177985) := rfl
  have hInt4 : (2434323177985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2434323177985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5925929334874989988660225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (235299922433 : Int) * (235299922433 : Int) * (5925929334874989988660225 : Int) = (55366053496975816639489 : Int) * 2434323177985 * 2434323177985 := rfl
  have hBridge8 : (q11EdgeS004G021082E0LogY * q11EdgeS004G021082E0LogY) = N3.frac (55366053496975816639489) (5925929334874989988660225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082E0LogY ^ 2) = (q11EdgeS004G021082E0LogY * q11EdgeS004G021082E0LogY) := pow_two q11EdgeS004G021082E0LogY
  have hBridge10 : (q11EdgeS004G021082E0LogY ^ 2) = N3.frac (55366053496975816639489) (5925929334874989988660225) := hBridge9.trans hBridge8
  have hInt11 : (208098718122280426682587574593832873554656539698024274686041802557748890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5925929334874989988660225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1233178298270703274462403524557422137300370353233265303163207655780576877302740113958671823812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (169719093736290358222428487018931979726334696111650851346893626887169 : Int) * (55366053496975816639489 : Int) * (1233178298270703274462403524557422137300370353233265303163207655780576877302740113958671823812890625 : Int) = (9396676423261705205638844525850291720104871088896990025580991368557874438381012269352816641 : Int) * 208098718122280426682587574593832873554656539698024274686041802557748890625 * 5925929334874989988660225 := rfl
  have hBridge15 : (q11EdgeS004G021082E0LogP3 * (q11EdgeS004G021082E0LogY ^ 2)) = N3.frac (9396676423261705205638844525850291720104871088896990025580991368557874438381012269352816641) (1233178298270703274462403524557422137300370353233265303163207655780576877302740113958671823812890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1233178298270703274462403524557422137300370353233265303163207655780576877302740113958671823812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1233178298270703274462403524557422137300370353233265303163207655780576877302740113958671823812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9396676423261705205638844525850291720104871088896990025580991368557874438381012269352816641 : Int) * 1233178298270703274462403524557422137300370353233265303163207655780576877302740113958671823812890625 = (9396676423261705205638844525850291720104871088896990025580991368557874438381012269352816641 : Int) * 1233178298270703274462403524557422137300370353233265303163207655780576877302740113958671823812890625 := rfl
  have hBridge19 : (q11EdgeS004G021082E0LogP3 * (q11EdgeS004G021082E0LogY ^ 2)) = q11EdgeS004G021082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082E0LogY ^ 2) 3 q11EdgeS004G021082E0LogP3 q11EdgeS004G021082E0LogP4 q11EdgeS004G021082E0LogP3_exact hBridge19
theorem q11EdgeS004G021082E0LogP5_exact : (q11EdgeS004G021082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G021082E0LogP5 := by
  have hBridge1 : q11EdgeS004G021082E0LogP5 = N3.frac (520256889544078942433294700236004281221148326694677578074322589578739123669517341026290180038350970175517416936449) (7307727452853580672166528347169011446634837113517258042989522822202519198204310306928129637909106765373437137090928212890625) := rfl
  have hBridge2 : q11EdgeS004G021082E0LogP4 = N3.frac (9396676423261705205638844525850291720104871088896990025580991368557874438381012269352816641) (1233178298270703274462403524557422137300370353233265303163207655780576877302740113958671823812890625) := rfl
  have hBridge3 : q11EdgeS004G021082E0LogY = N3.frac (235299922433) (2434323177985) := rfl
  have hInt4 : (2434323177985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2434323177985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5925929334874989988660225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (235299922433 : Int) * (235299922433 : Int) * (5925929334874989988660225 : Int) = (55366053496975816639489 : Int) * 2434323177985 * 2434323177985 := rfl
  have hBridge8 : (q11EdgeS004G021082E0LogY * q11EdgeS004G021082E0LogY) = N3.frac (55366053496975816639489) (5925929334874989988660225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082E0LogY ^ 2) = (q11EdgeS004G021082E0LogY * q11EdgeS004G021082E0LogY) := pow_two q11EdgeS004G021082E0LogY
  have hBridge10 : (q11EdgeS004G021082E0LogY ^ 2) = N3.frac (55366053496975816639489) (5925929334874989988660225) := hBridge9.trans hBridge8
  have hInt11 : (1233178298270703274462403524557422137300370353233265303163207655780576877302740113958671823812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5925929334874989988660225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7307727452853580672166528347169011446634837113517258042989522822202519198204310306928129637909106765373437137090928212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9396676423261705205638844525850291720104871088896990025580991368557874438381012269352816641 : Int) * (55366053496975816639489 : Int) * (7307727452853580672166528347169011446634837113517258042989522822202519198204310306928129637909106765373437137090928212890625 : Int) = (520256889544078942433294700236004281221148326694677578074322589578739123669517341026290180038350970175517416936449 : Int) * 1233178298270703274462403524557422137300370353233265303163207655780576877302740113958671823812890625 * 5925929334874989988660225 := rfl
  have hBridge15 : (q11EdgeS004G021082E0LogP4 * (q11EdgeS004G021082E0LogY ^ 2)) = N3.frac (520256889544078942433294700236004281221148326694677578074322589578739123669517341026290180038350970175517416936449) (7307727452853580672166528347169011446634837113517258042989522822202519198204310306928129637909106765373437137090928212890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7307727452853580672166528347169011446634837113517258042989522822202519198204310306928129637909106765373437137090928212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7307727452853580672166528347169011446634837113517258042989522822202519198204310306928129637909106765373437137090928212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (520256889544078942433294700236004281221148326694677578074322589578739123669517341026290180038350970175517416936449 : Int) * 7307727452853580672166528347169011446634837113517258042989522822202519198204310306928129637909106765373437137090928212890625 = (520256889544078942433294700236004281221148326694677578074322589578739123669517341026290180038350970175517416936449 : Int) * 7307727452853580672166528347169011446634837113517258042989522822202519198204310306928129637909106765373437137090928212890625 := rfl
  have hBridge19 : (q11EdgeS004G021082E0LogP4 * (q11EdgeS004G021082E0LogY ^ 2)) = q11EdgeS004G021082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082E0LogY ^ 2) 4 q11EdgeS004G021082E0LogP4 q11EdgeS004G021082E0LogP5 q11EdgeS004G021082E0LogP4_exact hBridge19
theorem q11EdgeS004G021082E0LogP6_exact : (q11EdgeS004G021082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G021082E0LogP6 := by
  have hBridge1 : q11EdgeS004G021082E0LogP6 = N3.frac (28804570778667713106434801759742883578305817775234641515527476943756565322557502311582254840369696420246782248440988036572419356656834561) (43305076484136324073231437141087658659167376174976346700891951932852612755094548685159164185682135447792464659005473512327374786835637493418212890625) := rfl
  have hBridge2 : q11EdgeS004G021082E0LogP5 = N3.frac (520256889544078942433294700236004281221148326694677578074322589578739123669517341026290180038350970175517416936449) (7307727452853580672166528347169011446634837113517258042989522822202519198204310306928129637909106765373437137090928212890625) := rfl
  have hBridge3 : q11EdgeS004G021082E0LogY = N3.frac (235299922433) (2434323177985) := rfl
  have hInt4 : (2434323177985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2434323177985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5925929334874989988660225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (235299922433 : Int) * (235299922433 : Int) * (5925929334874989988660225 : Int) = (55366053496975816639489 : Int) * 2434323177985 * 2434323177985 := rfl
  have hBridge8 : (q11EdgeS004G021082E0LogY * q11EdgeS004G021082E0LogY) = N3.frac (55366053496975816639489) (5925929334874989988660225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082E0LogY ^ 2) = (q11EdgeS004G021082E0LogY * q11EdgeS004G021082E0LogY) := pow_two q11EdgeS004G021082E0LogY
  have hBridge10 : (q11EdgeS004G021082E0LogY ^ 2) = N3.frac (55366053496975816639489) (5925929334874989988660225) := hBridge9.trans hBridge8
  have hInt11 : (7307727452853580672166528347169011446634837113517258042989522822202519198204310306928129637909106765373437137090928212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5925929334874989988660225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (43305076484136324073231437141087658659167376174976346700891951932852612755094548685159164185682135447792464659005473512327374786835637493418212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (520256889544078942433294700236004281221148326694677578074322589578739123669517341026290180038350970175517416936449 : Int) * (55366053496975816639489 : Int) * (43305076484136324073231437141087658659167376174976346700891951932852612755094548685159164185682135447792464659005473512327374786835637493418212890625 : Int) = (28804570778667713106434801759742883578305817775234641515527476943756565322557502311582254840369696420246782248440988036572419356656834561 : Int) * 7307727452853580672166528347169011446634837113517258042989522822202519198204310306928129637909106765373437137090928212890625 * 5925929334874989988660225 := rfl
  have hBridge15 : (q11EdgeS004G021082E0LogP5 * (q11EdgeS004G021082E0LogY ^ 2)) = N3.frac (28804570778667713106434801759742883578305817775234641515527476943756565322557502311582254840369696420246782248440988036572419356656834561) (43305076484136324073231437141087658659167376174976346700891951932852612755094548685159164185682135447792464659005473512327374786835637493418212890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (43305076484136324073231437141087658659167376174976346700891951932852612755094548685159164185682135447792464659005473512327374786835637493418212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (43305076484136324073231437141087658659167376174976346700891951932852612755094548685159164185682135447792464659005473512327374786835637493418212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (28804570778667713106434801759742883578305817775234641515527476943756565322557502311582254840369696420246782248440988036572419356656834561 : Int) * 43305076484136324073231437141087658659167376174976346700891951932852612755094548685159164185682135447792464659005473512327374786835637493418212890625 = (28804570778667713106434801759742883578305817775234641515527476943756565322557502311582254840369696420246782248440988036572419356656834561 : Int) * 43305076484136324073231437141087658659167376174976346700891951932852612755094548685159164185682135447792464659005473512327374786835637493418212890625 := rfl
  have hBridge19 : (q11EdgeS004G021082E0LogP5 * (q11EdgeS004G021082E0LogY ^ 2)) = q11EdgeS004G021082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082E0LogY ^ 2) 5 q11EdgeS004G021082E0LogP5 q11EdgeS004G021082E0LogP6 q11EdgeS004G021082E0LogP5_exact hBridge19
def q11EdgeS004G021082E0LogPositive : QI := ⟨((108591779903 : Rat) / 68719476736), ((868734239225 : Rat) / 549755813888)⟩
theorem q11EdgeS004G021082E0LogPositive_exact : logPos q11EdgeS004G021082E0LogArgument q11EdgeS004G021082E0LogK = q11EdgeS004G021082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G021082E0LogArgument q11EdgeS004G021082E0LogK q11EdgeS004G021082E0LogDown q11EdgeS004G021082E0LogUp q11EdgeS004G021082E0LogY q11EdgeS004G021082E0LogH0 q11EdgeS004G021082E0LogP6 q11EdgeS004G021082E0LogPositive
    q11EdgeS004G021082E0LogDown_exact q11EdgeS004G021082E0LogUp_exact q11EdgeS004G021082E0LogY_exact q11EdgeS004G021082E0LogH0_exact q11EdgeS004G021082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G021082E0LogDown = N3.frac (1334811550209) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G021082E0LogUp = N3.frac (667405775105) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G021082E0LogY = N3.frac (235299922433) (2434323177985) := rfl
  have hBridge7 : q11EdgeS004G021082E0LogH0 = N3.frac (5080115938737601606135262366174059408101587912937031628286524672566970915460189995049092523602142208327925264787865715123231612) (5064255124827531405811404144588124932517942119667459823791739315786345804355587042701193839071010988403791936004013251533203125) := rfl
  have hBridge8 : q11EdgeS004G021082E0LogP6 = N3.frac (28804570778667713106434801759742883578305817775234641515527476943756565322557502311582254840369696420246782248440988036572419356656834561) (43305076484136324073231437141087658659167376174976346700891951932852612755094548685159164185682135447792464659005473512327374786835637493418212890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1334811550209 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1334811550208 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G021082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2434323177985 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2434323177984 rfl
  have hInt15 : (0 : Int) * 2434323177985 ≤ (235299922433 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 235299922433 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G021082E0LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2434323177985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5064255124827531405811404144588124932517942119667459823791739315786345804355587042701193839071010988403791936004013251533203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12328033629596979126817212034808964724619290528781177969645014963995686797729063704778658085080846129377974768078005280186360204996533203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (235299922433 : Int) * (5080115938737601606135262366174059408101587912937031628286524672566970915460189995049092523602142208327925264787865715123231612 : Int) * (12328033629596979126817212034808964724619290528781177969645014963995686797729063704778658085080846129377974768078005280186360204996533203125 : Int) = (1195350886335604637864083451666860221703037527698213899349086944154148979405549706334494124830624283372196141432405788968116473339893551996 : Int) * 2434323177985 * 5064255124827531405811404144588124932517942119667459823791739315786345804355587042701193839071010988403791936004013251533203125 := rfl
  have hBridge21 : (q11EdgeS004G021082E0LogY * q11EdgeS004G021082E0LogH0) = N3.frac (1195350886335604637864083451666860221703037527698213899349086944154148979405549706334494124830624283372196141432405788968116473339893551996) (12328033629596979126817212034808964724619290528781177969645014963995686797729063704778658085080846129377974768078005280186360204996533203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (12328033629596979126817212034808964724619290528781177969645014963995686797729063704778658085080846129377974768078005280186360204996533203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (12328033629596979126817212034808964724619290528781177969645014963995686797729063704778658085080846129377974768078005280186360204996533203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (1195350886335604637864083451666860221703037527698213899349086944154148979405549706334494124830624283372196141432405788968116473339893551996 : Int) * (12328033629596979126817212034808964724619290528781177969645014963995686797729063704778658085080846129377974768078005280186360204996533203125 : Int) = (2390701772671209275728166903333720443406075055396427798698173888308297958811099412668988249661248566744392282864811577936232946679787103992 : Int) * 1 * 12328033629596979126817212034808964724619290528781177969645014963995686797729063704778658085080846129377974768078005280186360204996533203125 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G021082E0LogY * q11EdgeS004G021082E0LogH0)) = N3.frac (2390701772671209275728166903333720443406075055396427798698173888308297958811099412668988249661248566744392282864811577936232946679787103992) (12328033629596979126817212034808964724619290528781177969645014963995686797729063704778658085080846129377974768078005280186360204996533203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2434323177985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (43305076484136324073231437141087658659167376174976346700891951932852612755094548685159164185682135447792464659005473512327374786835637493418212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (105418551409746226855924611929701272046647231124302393733120466663291635608592308254405959766036130598311373621446003630038515064801891004831243524585543212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (235299922433 : Int) * (28804570778667713106434801759742883578305817775234641515527476943756565322557502311582254840369696420246782248440988036572419356656834561 : Int) * (105418551409746226855924611929701272046647231124302393733120466663291635608592308254405959766036130598311373621446003630038515064801891004831243524585543212890625 : Int) = (6777713269936371305025606327239232407999108404065343776978176889946115724032277919097522761438228364727825633776005820183371241808500934402613606913 : Int) * 2434323177985 * 43305076484136324073231437141087658659167376174976346700891951932852612755094548685159164185682135447792464659005473512327374786835637493418212890625 := rfl
  have hBridge31 : (q11EdgeS004G021082E0LogY * q11EdgeS004G021082E0LogP6) = N3.frac (6777713269936371305025606327239232407999108404065343776978176889946115724032277919097522761438228364727825633776005820183371241808500934402613606913) (105418551409746226855924611929701272046647231124302393733120466663291635608592308254405959766036130598311373621446003630038515064801891004831243524585543212890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2434323177985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2434323177985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5925929334874989988660225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (235299922433 : Int) * (235299922433 : Int) * (5925929334874989988660225 : Int) = (55366053496975816639489 : Int) * 2434323177985 * 2434323177985 := rfl
  have hBridge36 : (q11EdgeS004G021082E0LogY * q11EdgeS004G021082E0LogY) = N3.frac (55366053496975816639489) (5925929334874989988660225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G021082E0LogY ^ 2) = (q11EdgeS004G021082E0LogY * q11EdgeS004G021082E0LogY) := pow_two q11EdgeS004G021082E0LogY
  have hBridge38 : (q11EdgeS004G021082E0LogY ^ 2) = N3.frac (55366053496975816639489) (5925929334874989988660225) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5925929334874989988660225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5925929334874989988660225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5925929334874989988660225 - (55366053496975816639489 : Int) * 1) * (5925929334874989988660225 : Int) = (5870563281378014172020736 : Int) * 1 * 5925929334874989988660225 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G021082E0LogY ^ 2)) = N3.frac (5870563281378014172020736) (5925929334874989988660225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (105418551409746226855924611929701272046647231124302393733120466663291635608592308254405959766036130598311373621446003630038515064801891004831243524585543212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5925929334874989988660225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (104433624181104403918546115777791077234970723477405230720805948369572040301653266895370436428375549708257641991820613526575532379053998601209810360729600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5870563281378014172020736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (6777713269936371305025606327239232407999108404065343776978176889946115724032277919097522761438228364727825633776005820183371241808500934402613606913 : Int) * 5925929334874989988660225 * (104433624181104403918546115777791077234970723477405230720805948369572040301653266895370436428375549708257641991820613526575532379053998601209810360729600000000000 : Int) = (6777713269936371305025606327239232407999108404065343776978176889946115724032277919097522761438228364727825633776005820183371241808500934402613606913 : Int) * 105418551409746226855924611929701272046647231124302393733120466663291635608592308254405959766036130598311373621446003630038515064801891004831243524585543212890625 * (5870563281378014172020736 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G021082E0LogY * q11EdgeS004G021082E0LogP6) / ((1 : Rat) - (q11EdgeS004G021082E0LogY ^ 2))) = N3.frac (6777713269936371305025606327239232407999108404065343776978176889946115724032277919097522761438228364727825633776005820183371241808500934402613606913) (104433624181104403918546115777791077234970723477405230720805948369572040301653266895370436428375549708257641991820613526575532379053998601209810360729600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (104433624181104403918546115777791077234970723477405230720805948369572040301653266895370436428375549708257641991820613526575532379053998601209810360729600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (52216812090552201959273057888895538617485361738702615360402974184786020150826633447685218214187774854128820995910306763287766189526999300604905180364800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (6777713269936371305025606327239232407999108404065343776978176889946115724032277919097522761438228364727825633776005820183371241808500934402613606913 : Int) * (52216812090552201959273057888895538617485361738702615360402974184786020150826633447685218214187774854128820995910306763287766189526999300604905180364800000000000 : Int) = (6777713269936371305025606327239232407999108404065343776978176889946115724032277919097522761438228364727825633776005820183371241808500934402613606913 : Int) * 1 * 104433624181104403918546115777791077234970723477405230720805948369572040301653266895370436428375549708257641991820613526575532379053998601209810360729600000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G021082E0LogY * q11EdgeS004G021082E0LogP6) / ((1 : Rat) - (q11EdgeS004G021082E0LogY ^ 2)))) = N3.frac (6777713269936371305025606327239232407999108404065343776978176889946115724032277919097522761438228364727825633776005820183371241808500934402613606913) (52216812090552201959273057888895538617485361738702615360402974184786020150826633447685218214187774854128820995910306763287766189526999300604905180364800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS004G021082E0LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G021082E0LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS004G021082E0LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G021082E0LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((667405775105 : Int) * 1099511627776 - (1334811550209 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS004G021082E0LogUp - q11EdgeS004G021082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1334811550209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1334811550209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1334811550209 : Int) = (1 : Int) * 1099511627776 * (1334811550209 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G021082E0LogUp - q11EdgeS004G021082E0LogDown) / q11EdgeS004G021082E0LogDown) = N3.frac (1) (1334811550209) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (12328033629596979126817212034808964724619290528781177969645014963995686797729063704778658085080846129377974768078005280186360204996533203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (52216812090552201959273057888895538617485361738702615360402974184786020150826633447685218214187774854128820995910306763287766189526999300604905180364800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (12062083592917558652592076372334869420639118561640304148253087036685570654840952326415285407477375991303757650055280862319473989780736838439733096664268800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((2390701772671209275728166903333720443406075055396427798698173888308297958811099412668988249661248566744392282864811577936232946679787103992 : Int) * 52216812090552201959273057888895538617485361738702615360402974184786020150826633447685218214187774854128820995910306763287766189526999300604905180364800000000000 - (6777713269936371305025606327239232407999108404065343776978176889946115724032277919097522761438228364727825633776005820183371241808500934402613606913 : Int) * 12328033629596979126817212034808964724619290528781177969645014963995686797729063704778658085080846129377974768078005280186360204996533203125) * (12062083592917558652592076372334869420639118561640304148253087036685570654840952326415285407477375991303757650055280862319473989780736838439733096664268800000000000 : Int) = (2339127673893255950084843724013810523065364809737328586384521303735361776428152063039824767341596369781780660286909900803008101186846364011663788848513969592199449 : Int) * 12328033629596979126817212034808964724619290528781177969645014963995686797729063704778658085080846129377974768078005280186360204996533203125 * 52216812090552201959273057888895538617485361738702615360402974184786020150826633447685218214187774854128820995910306763287766189526999300604905180364800000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G021082E0LogY * q11EdgeS004G021082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G021082E0LogY * q11EdgeS004G021082E0LogP6) / ((1 : Rat) - (q11EdgeS004G021082E0LogY ^ 2))))) = N3.frac (2339127673893255950084843724013810523065364809737328586384521303735361776428152063039824767341596369781780660286909900803008101186846364011663788848513969592199449) (12062083592917558652592076372334869420639118561640304148253087036685570654840952326415285407477375991303757650055280862319473989780736838439733096664268800000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G021082E0LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (12062083592917558652592076372334869420639118561640304148253087036685570654840952326415285407477375991303757650055280862319473989780736838439733096664268800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (117793785087085533716719495823582709185928892203518595197784053092632525926181175062649271557396249915075758301321102171088613181452508187888018522112000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((2339127673893255950084843724013810523065364809737328586384521303735361776428152063039824767341596369781780660286909900803008101186846364011663788848513969592199449 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 12062083592917558652592076372334869420639118561640304148253087036685570654840952326415285407477375991303757650055280862319473989780736838439733096664268800000000000) * (117793785087085533716719495823582709185928892203518595197784053092632525926181175062649271557396249915075758301321102171088613181452508187888018522112000000000000000000000 : Int) = (186139903731558766742600795690104801357548136524089063609140975605320394435354862803774205705008696034982005733604089898851577251945433191502083502268535128840884536798033 : Int) * 12062083592917558652592076372334869420639118561640304148253087036685570654840952326415285407477375991303757650055280862319473989780736838439733096664268800000000000 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G021082E0LogY * q11EdgeS004G021082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G021082E0LogY * q11EdgeS004G021082E0LogP6) / ((1 : Rat) - (q11EdgeS004G021082E0LogY ^ 2))))) + ((q11EdgeS004G021082E0LogK : Rat) * L2.lo)) = N3.frac (186139903731558766742600795690104801357548136524089063609140975605320394435354862803774205705008696034982005733604089898851577251945433191502083502268535128840884536798033) (117793785087085533716719495823582709185928892203518595197784053092632525926181175062649271557396249915075758301321102171088613181452508187888018522112000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (12328033629596979126817212034808964724619290528781177969645014963995686797729063704778658085080846129377974768078005280186360204996533203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (52216812090552201959273057888895538617485361738702615360402974184786020150826633447685218214187774854128820995910306763287766189526999300604905180364800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2412416718583511730518415274466973884127823712328060829650617407337114130968190465283057081495475198260751530011056172463894797956147367687946619332853760000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((2390701772671209275728166903333720443406075055396427798698173888308297958811099412668988249661248566744392282864811577936232946679787103992 : Int) * 52216812090552201959273057888895538617485361738702615360402974184786020150826633447685218214187774854128820995910306763287766189526999300604905180364800000000000 + (6777713269936371305025606327239232407999108404065343776978176889946115724032277919097522761438228364727825633776005820183371241808500934402613606913 : Int) * 12328033629596979126817212034808964724619290528781177969645014963995686797729063704778658085080846129377974768078005280186360204996533203125) * (2412416718583511730518415274466973884127823712328060829650617407337114130968190465283057081495475198260751530011056172463894797956147367687946619332853760000000000 : Int) = (467825534779277450723110865511346470637709867021964834893439898512065138830261433700865535948043885059513024358282831249162523175154216305075863256041595415718651 : Int) * 12328033629596979126817212034808964724619290528781177969645014963995686797729063704778658085080846129377974768078005280186360204996533203125 * 52216812090552201959273057888895538617485361738702615360402974184786020150826633447685218214187774854128820995910306763287766189526999300604905180364800000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G021082E0LogY * q11EdgeS004G021082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G021082E0LogY * q11EdgeS004G021082E0LogP6) / ((1 : Rat) - (q11EdgeS004G021082E0LogY ^ 2))))) = N3.frac (467825534779277450723110865511346470637709867021964834893439898512065138830261433700865535948043885059513024358282831249162523175154216305075863256041595415718651) (2412416718583511730518415274466973884127823712328060829650617407337114130968190465283057081495475198260751530011056172463894797956147367687946619332853760000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (2412416718583511730518415274466973884127823712328060829650617407337114130968190465283057081495475198260751530011056172463894797956147367687946619332853760000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1334811550209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2412416718583511730518415274466973884127823712328060829650617407337114130968190465283057081495475198260751530011056172463894797956147367687946619332853760000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((467825534779277450723110865511346470637709867021964834893439898512065138830261433700865535948043885059513024358282831249162523175154216305075863256041595415718651 : Int) * 1334811550209 + (1 : Int) * 2412416718583511730518415274466973884127823712328060829650617407337114130968190465283057081495475198260751530011056172463894797956147367687946619332853760000000000) * (2412416718583511730518415274466973884127823712328060829650617407337114130968190465283057081495475198260751530011056172463894797956147367687946619332853760000000000 : Int) = (467825534781084759566224924707423682362830792618973304188265292214293824312921003784067423373945962854301315588719066733377416997628993354359650892122235415718651 : Int) * 2412416718583511730518415274466973884127823712328060829650617407337114130968190465283057081495475198260751530011056172463894797956147367687946619332853760000000000 * 1334811550209 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G021082E0LogY * q11EdgeS004G021082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G021082E0LogY * q11EdgeS004G021082E0LogP6) / ((1 : Rat) - (q11EdgeS004G021082E0LogY ^ 2))))) + ((q11EdgeS004G021082E0LogUp - q11EdgeS004G021082E0LogDown) / q11EdgeS004G021082E0LogDown)) = N3.frac (467825534781084759566224924707423682362830792618973304188265292214293824312921003784067423373945962854301315588719066733377416997628993354359650892122235415718651) (2412416718583511730518415274466973884127823712328060829650617407337114130968190465283057081495475198260751530011056172463894797956147367687946619332853760000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G021082E0LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (2412416718583511730518415274466973884127823712328060829650617407337114130968190465283057081495475198260751530011056172463894797956147367687946619332853760000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (117793785087085533716719495823582709185928892203518595197784053092632525926181175062649271557396249915075758301321102171088613181452508187888018522112000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((467825534781084759566224924707423682362830792618973304188265292214293824312921003784067423373945962854301315588719066733377416997628993354359650892122235415718651 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 2412416718583511730518415274466973884127823712328060829650617407337114130968190465283057081495475198260751530011056172463894797956147367687946619332853760000000000) * (117793785087085533716719495823582709185928892203518595197784053092632525926181175062649271557396249915075758301321102171088613181452508187888018522112000000000000000000000 : Int) = (186139903731677593380983657669686276026043969591493435419669133754337854918098604307230099170221736553952283941334951078993046969732632063423698869374576937075975085561007 : Int) * 2412416718583511730518415274466973884127823712328060829650617407337114130968190465283057081495475198260751530011056172463894797956147367687946619332853760000000000 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G021082E0LogY * q11EdgeS004G021082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G021082E0LogY * q11EdgeS004G021082E0LogP6) / ((1 : Rat) - (q11EdgeS004G021082E0LogY ^ 2))))) + ((q11EdgeS004G021082E0LogUp - q11EdgeS004G021082E0LogDown) / q11EdgeS004G021082E0LogDown)) + ((q11EdgeS004G021082E0LogK : Rat) * L2.hi)) = N3.frac (186139903731677593380983657669686276026043969591493435419669133754337854918098604307230099170221736553952283941334951078993046969732632063423698869374576937075975085561007) (117793785087085533716719495823582709185928892203518595197784053092632525926181175062649271557396249915075758301321102171088613181452508187888018522112000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (117793785087085533716719495823582709185928892203518595197784053092632525926181175062649271557396249915075758301321102171088613181452508187888018522112000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1737468478448 : Int) * 117793785087085533716719495823582709185928892203518595197784053092632525926181175062649271557396249915075758301321102171088613181452508187888018522112000000000000000000000 ≤ (186139903731558766742600795690104801357548136524089063609140975605320394435354862803774205705008696034982005733604089898851577251945433191502083502268535128840884536798033 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 64900721339469406361995031313341105506981414317901172731850191870479402292981262370751413090435170578217410341654777154810175334857317851173764736702841154473034784964608 rfl
  have hInt114 : (186139903731558766742600795690104801357548136524089063609140975605320394435354862803774205705008696034982005733604089898851577251945433191502083502268535128840884536798033 : Int) * 1099511627776 < ((1737468478448 : Int)+1) * 117793785087085533716719495823582709185928892203518595197784053092632525926181175062649271557396249915075758301321102171088613181452508187888018522112000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 52893063747616127354724464510241603678947477885617422465933861222153123633199912691897858466961079336858347959666325016278437846595190336714253785409158845526965215035391 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G021082E0LogY * q11EdgeS004G021082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G021082E0LogY * q11EdgeS004G021082E0LogP6) / ((1 : Rat) - (q11EdgeS004G021082E0LogY ^ 2))))) + ((q11EdgeS004G021082E0LogK : Rat) * L2.lo))) = N3.frac (1737468478448) 1099511627776 := root129_rdn_cert (1737468478448 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (117793785087085533716719495823582709185928892203518595197784053092632525926181175062649271557396249915075758301321102171088613181452508187888018522112000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1737468478450 : Int)-1) * 117793785087085533716719495823582709185928892203518595197784053092632525926181175062649271557396249915075758301321102171088613181452508187888018522112000000000000000000000 < (186139903731677593380983657669686276026043969591493435419669133754337854918098604307230099170221736553952283941334951078993046969732632063423698869374576937075975085561007 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 77758206843874568116444423462121797736000498726925998243413289205172855508159040664933553168293320208880695527969410348935934595371063029425581191465692107603680723730431 rfl
  have hInt118 : (186139903731677593380983657669686276026043969591493435419669133754337854918098604307230099170221736553952283941334951078993046969732632063423698869374576937075975085561007 : Int) * 1099511627776 ≤ (1737468478450 : Int) * 117793785087085533716719495823582709185928892203518595197784053092632525926181175062649271557396249915075758301321102171088613181452508187888018522112000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40035578243210965600275072361460911449928393476592596954370763887459670418022134397715718389102929706195062773351691822152678586081445158462437330646307892396319276269568 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G021082E0LogY * q11EdgeS004G021082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G021082E0LogY * q11EdgeS004G021082E0LogP6) / ((1 : Rat) - (q11EdgeS004G021082E0LogY ^ 2))))) + ((q11EdgeS004G021082E0LogUp - q11EdgeS004G021082E0LogDown) / q11EdgeS004G021082E0LogDown)) + ((q11EdgeS004G021082E0LogK : Rat) * L2.hi))) = N3.frac (1737468478450) 1099511627776 := root129_rup_cert (1737468478450 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G021082E0LogPositive.lo = N3.frac (108591779903) (68719476736) := rfl
  have hBridge121 : q11EdgeS004G021082E0LogPositive.hi = N3.frac (868734239225) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1737468478448 : Int) * 68719476736 = (108591779903 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G021082E0LogY * q11EdgeS004G021082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G021082E0LogY * q11EdgeS004G021082E0LogP6) / ((1 : Rat) - (q11EdgeS004G021082E0LogY ^ 2))))) + ((q11EdgeS004G021082E0LogK : Rat) * L2.lo))) = q11EdgeS004G021082E0LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1737468478450 : Int) * 549755813888 = (868734239225 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G021082E0LogY * q11EdgeS004G021082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G021082E0LogY * q11EdgeS004G021082E0LogP6) / ((1 : Rat) - (q11EdgeS004G021082E0LogY ^ 2))))) + ((q11EdgeS004G021082E0LogUp - q11EdgeS004G021082E0LogDown) / q11EdgeS004G021082E0LogDown)) + ((q11EdgeS004G021082E0LogK : Rat) * L2.hi))) = q11EdgeS004G021082E0LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G021082E0LogValue : QI := ⟨((108591779903 : Rat) / 68719476736), ((868734239225 : Rat) / 549755813888)⟩
theorem q11EdgeS004G021082E0LogValue_exact : logI q11EdgeS004G021082E0LogArgument = q11EdgeS004G021082E0LogValue := by
  refine q11LogI082_exact q11EdgeS004G021082E0LogArgument q11EdgeS004G021082E0LogK q11EdgeS004G021082E0LogPositive q11EdgeS004G021082E0LogValue q11EdgeS004G021082E0LogK_exact q11EdgeS004G021082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G021082E0LogArgument = N3.frac (10158726420260788015270023162981912524739521) (2091987782978873614109490186272388025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2091987782978873614109490186272388025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2091987782978873614109490186272388024999999 rfl
  have hInt7 : (0 : Int) * 2091987782978873614109490186272388025000000 < (10158726420260788015270023162981912524739521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10158726420260788015270023162981912524739520 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G021082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G021082E0LogPositive.lo = N3.frac (108591779903) (68719476736) := rfl
  have hBridge10 : q11EdgeS004G021082E0LogPositive.hi = N3.frac (868734239225) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G021082E0LogValue.lo = N3.frac (108591779903) (68719476736) := rfl
  have hBridge12 : q11EdgeS004G021082E0LogValue.hi = N3.frac (868734239225) (549755813888) := rfl
  have hInt13 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (108591779903 : Int) * 68719476736 = (108591779903 : Int) * 68719476736 := rfl
  have hBridge16 : q11EdgeS004G021082E0LogPositive.lo = q11EdgeS004G021082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (868734239225 : Int) * 549755813888 = (868734239225 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G021082E0LogPositive.hi = q11EdgeS004G021082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G021082E0AtanMagnitude : Rat := ((2978505142607437752289 : Rat) / 1134563147525000000000)
def q11EdgeS004G021082E0AtanReduced : Rat := ((1134563147525000000000 : Rat) / 2978505142607437752289)
def q11EdgeS004G021082E0AtanRatio : Rat := ((-709378847557437752289 : Rat) / 7091573432739875504578)
def q11EdgeS004G021082E0AtanDown : Rat := ((-109985505867 : Rat) / 1099511627776)
def q11EdgeS004G021082E0AtanUp : Rat := ((-54992752933 : Rat) / 549755813888)
def q11EdgeS004G021082E0AtanIndex : Nat := 2
theorem q11EdgeS004G021082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G021082E0AtanArgument = q11EdgeS004G021082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS004G021082E0AtanArgument = N3.frac (2978505142607437752289) (1134563147525000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1134563147525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1134563147524999999999 rfl
  have hInt5 : (0 : Int) * 1134563147525000000000 ≤ (2978505142607437752289 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2978505142607437752289 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G021082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G021082E0AtanMagnitude = N3.frac (2978505142607437752289) (1134563147525000000000) := rfl
  have hInt8 : (1134563147525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1134563147525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2978505142607437752289 : Int) * 1134563147525000000000 = (2978505142607437752289 : Int) * 1134563147525000000000 := rfl
  have hBridge11 : q11EdgeS004G021082E0AtanArgument = q11EdgeS004G021082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G021082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS004G021082E0AtanMagnitude = q11EdgeS004G021082E0AtanReduced := by
  have hBridge1 : q11EdgeS004G021082E0AtanMagnitude = N3.frac (2978505142607437752289) (1134563147525000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1134563147525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1134563147524999999999 rfl
  have hInt5 : (1 : Int) * 1134563147525000000000 < (2978505142607437752289 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1843941995082437752288 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G021082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1134563147525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2978505142607437752289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2978505142607437752289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1134563147525000000000 * (2978505142607437752289 : Int) = (1134563147525000000000 : Int) * 1 * (2978505142607437752289 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G021082E0AtanMagnitude) = N3.frac (1134563147525000000000) (2978505142607437752289) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G021082E0AtanReduced = N3.frac (1134563147525000000000) (2978505142607437752289) := rfl
  have hInt14 : (2978505142607437752289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2978505142607437752289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1134563147525000000000 : Int) * 2978505142607437752289 = (1134563147525000000000 : Int) * 2978505142607437752289 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G021082E0AtanMagnitude) = q11EdgeS004G021082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G021082E0AtanIndex_exact : atIdx q11EdgeS004G021082E0AtanReduced = q11EdgeS004G021082E0AtanIndex := by
  have hBridge1 : q11EdgeS004G021082E0AtanReduced = N3.frac (1134563147525000000000) (2978505142607437752289) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (2978505142607437752289 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2978505142607437752288 rfl
  have hInt12 : (1 : Int) * 2978505142607437752289 ≤ (1134563147525000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6098000037592562247711 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G021082E0AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (2978505142607437752289 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2978505142607437752288 rfl
  have hInt24 : (3 : Int) * 2978505142607437752289 ≤ (1134563147525000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 140989752377686743133 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G021082E0AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (2978505142607437752289 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2978505142607437752288 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (1134563147525000000000 : Int) * 8 < (5 : Int) * 2978505142607437752289 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5816020532837188761444 rfl
  have hBridge37 : q11EdgeS004G021082E0AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G021082E0AtanIndex]
theorem q11EdgeS004G021082E0AtanRatio_exact : (q11EdgeS004G021082E0AtanReduced - (q11EdgeS004G021082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS004G021082E0AtanReduced * ((q11EdgeS004G021082E0AtanIndex : Rat) / 4)) = q11EdgeS004G021082E0AtanRatio := by
  have hBridge1 : q11EdgeS004G021082E0AtanReduced = N3.frac (1134563147525000000000) (2978505142607437752289) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G021082E0AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G021082E0AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G021082E0AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G021082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2978505142607437752289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5957010285214875504578 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1134563147525000000000 : Int) * 2 - (1 : Int) * 2978505142607437752289) * (5957010285214875504578 : Int) = (-709378847557437752289 : Int) * 2978505142607437752289 * 2 := rfl
  have hBridge16 : (q11EdgeS004G021082E0AtanReduced - ((q11EdgeS004G021082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (-709378847557437752289) (5957010285214875504578) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2978505142607437752289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2978505142607437752289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1134563147525000000000 : Int) * (1 : Int) * (2978505142607437752289 : Int) = (567281573762500000000 : Int) * 2978505142607437752289 * 2 := rfl
  have hBridge22 : (q11EdgeS004G021082E0AtanReduced * ((q11EdgeS004G021082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (567281573762500000000) (2978505142607437752289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2978505142607437752289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2978505142607437752289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 2978505142607437752289 + (567281573762500000000 : Int) * 1) * (2978505142607437752289 : Int) = (3545786716369937752289 : Int) * 1 * 2978505142607437752289 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G021082E0AtanReduced * ((q11EdgeS004G021082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (3545786716369937752289) (2978505142607437752289) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5957010285214875504578 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2978505142607437752289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7091573432739875504578 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3545786716369937752289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-709378847557437752289 : Int) * 2978505142607437752289 * (7091573432739875504578 : Int) = (-709378847557437752289 : Int) * 5957010285214875504578 * (3545786716369937752289 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G021082E0AtanReduced - ((q11EdgeS004G021082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G021082E0AtanReduced * ((q11EdgeS004G021082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-709378847557437752289) (7091573432739875504578) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G021082E0AtanRatio = N3.frac (-709378847557437752289) (7091573432739875504578) := rfl
  have hInt35 : (7091573432739875504578 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (7091573432739875504578 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-709378847557437752289 : Int) * 7091573432739875504578 = (-709378847557437752289 : Int) * 7091573432739875504578 := rfl
  have hBridge38 : ((q11EdgeS004G021082E0AtanReduced - ((q11EdgeS004G021082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G021082E0AtanReduced * ((q11EdgeS004G021082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G021082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G021082E0AtanDown_exact : rdn q11EdgeS004G021082E0AtanRatio = q11EdgeS004G021082E0AtanDown := by
  have hBridge1 : q11EdgeS004G021082E0AtanRatio = N3.frac (-709378847557437752289) (7091573432739875504578) := rfl
  have hInt2 : 0 < (7091573432739875504578 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-109985505867 : Int) * 7091573432739875504578 ≤ (-709378847557437752289 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5131562518540144379862 rfl
  have hInt4 : (-709378847557437752289 : Int) * 1099511627776 < ((-109985505867 : Int)+1) * 7091573432739875504578 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1960010914199731124715 rfl
  have hBridge5 : (rdn q11EdgeS004G021082E0AtanRatio) = N3.frac (-109985505867) 1099511627776 := root129_rdn_cert (-109985505867 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G021082E0AtanDown = N3.frac (-109985505867) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-109985505867 : Int) * 1099511627776 = (-109985505867 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G021082E0AtanRatio) = q11EdgeS004G021082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G021082E0AtanUp_exact : rup q11EdgeS004G021082E0AtanRatio = q11EdgeS004G021082E0AtanUp := by
  have hBridge1 : q11EdgeS004G021082E0AtanRatio = N3.frac (-709378847557437752289) (7091573432739875504578) := rfl
  have hInt2 : 0 < (7091573432739875504578 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-109985505866 : Int)-1) * 7091573432739875504578 < (-709378847557437752289 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5131562518540144379861 rfl
  have hInt4 : (-709378847557437752289 : Int) * 1099511627776 ≤ (-109985505866 : Int) * 7091573432739875504578 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1960010914199731124716 rfl
  have hBridge5 : (rup q11EdgeS004G021082E0AtanRatio) = N3.frac (-109985505866) 1099511627776 := root129_rup_cert (-109985505866 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G021082E0AtanUp = N3.frac (-54992752933) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-109985505866 : Int) * 549755813888 = (-54992752933 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G021082E0AtanRatio) = q11EdgeS004G021082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G021082E0AtanH0 : Rat := ((990870012206628758081385843268228489234422273518176672121167863828408756853030035679045158539629311704811579157061727902677 : Rat) / (385 * 2 ^ 400))
def q11EdgeS004G021082E0AtanH1 : Rat := ((817452811414224670750224981749462430909186220875932003108748801972321983147245880628448587132068041 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS004G021082E0AtanH2 : Rat := ((135082356619165096400750225641924449669837524054282603810838928960474774757 : Rat) / (385 * 2 ^ 240))
def q11EdgeS004G021082E0AtanH3 : Rat := ((15952424631980099823977218823011203339375859023191 : Rat) / (77 * 2 ^ 160))
def q11EdgeS004G021082E0AtanH4 : Rat := ((13189312712253541898972735 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G021082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G021082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G021082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G021082E0AtanP1 : Rat := ((12096811500819891421689 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G021082E0AtanP2 : Rat := ((146332848486368393957949911190359209619612721 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G021082E0AtanP3 : Rat := ((1770160884517635828452348616370295166427156691624710138718279705769 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G021082E0AtanP4 : Rat := ((21413302546134448766659820132900234251297336342418273652768034559839318295715302025023841 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G021082E0AtanP5 : Rat := ((259032684510615063454298185482234134596384106169430616119395492997322738697170210283156295077460317651609487449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G021082E0AtanP6 : Rat := ((3133469557076258847634510408157986411650849078593783170531166756499957545604257601311893265940691463382891573501028507963601211881361 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G021082E0AtanH6_exact : hsum (-q11EdgeS004G021082E0AtanDown ^ 2) 6 0 = q11EdgeS004G021082E0AtanH6 := by
  have hBridge1 : q11EdgeS004G021082E0AtanDown = N3.frac (-109985505867) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-109985505867 : Int) * (-109985505867 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12096811500819891421689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G021082E0AtanDown * q11EdgeS004G021082E0AtanDown) = N3.frac (12096811500819891421689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082E0AtanDown ^ 2) = (q11EdgeS004G021082E0AtanDown * q11EdgeS004G021082E0AtanDown) := pow_two q11EdgeS004G021082E0AtanDown
  have hBridge8 : (q11EdgeS004G021082E0AtanDown ^ 2) = N3.frac (12096811500819891421689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G021082E0AtanDown ^ 2)) = N3.frac (-12096811500819891421689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12096811500819891421689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G021082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G021082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G021082E0AtanH5_exact : hsum (-q11EdgeS004G021082E0AtanDown ^ 2) 5 1 = q11EdgeS004G021082E0AtanH5 := by
  have hBridge1 : q11EdgeS004G021082E0AtanDown = N3.frac (-109985505867) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-109985505867 : Int) * (-109985505867 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12096811500819891421689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G021082E0AtanDown * q11EdgeS004G021082E0AtanDown) = N3.frac (12096811500819891421689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082E0AtanDown ^ 2) = (q11EdgeS004G021082E0AtanDown * q11EdgeS004G021082E0AtanDown) := pow_two q11EdgeS004G021082E0AtanDown
  have hBridge8 : (q11EdgeS004G021082E0AtanDown ^ 2) = N3.frac (12096811500819891421689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G021082E0AtanDown ^ 2)) = N3.frac (-12096811500819891421689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12096811500819891421689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G021082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G021082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-12096811500819891421689 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G021082E0AtanDown ^ 2)) * q11EdgeS004G021082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G021082E0AtanDown ^ 2)) * q11EdgeS004G021082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G021082E0AtanDown ^ 2)) * q11EdgeS004G021082E0AtanH6)) = q11EdgeS004G021082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G021082E0AtanDown ^ 2) 5 0 q11EdgeS004G021082E0AtanH6 q11EdgeS004G021082E0AtanH5 q11EdgeS004G021082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_bb482def62eb1374 : q11EdgeS004G021082E0AtanH4 = N3.frac (13189312712253541898972735) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G021082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082E0AtanH4_exact : hsum (-q11EdgeS004G021082E0AtanDown ^ 2) 4 2 = q11EdgeS004G021082E0AtanH4 := by
  have hBridge1 : q11EdgeS004G021082E0AtanDown = N3.frac (-109985505867) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-109985505867 : Int) * (-109985505867 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12096811500819891421689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G021082E0AtanDown * q11EdgeS004G021082E0AtanDown) = N3.frac (12096811500819891421689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082E0AtanDown ^ 2) = (q11EdgeS004G021082E0AtanDown * q11EdgeS004G021082E0AtanDown) := pow_two q11EdgeS004G021082E0AtanDown
  have hBridge8 : (q11EdgeS004G021082E0AtanDown ^ 2) = N3.frac (12096811500819891421689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G021082E0AtanDown ^ 2)) = N3.frac (-12096811500819891421689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12096811500819891421689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G021082E0AtanH4 = N3.frac (13189312712253541898972735) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_bb482def62eb1374
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G021082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-12096811500819891421689 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-12096811500819891421689 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G021082E0AtanDown ^ 2)) * q11EdgeS004G021082E0AtanH5) = N3.frac (-12096811500819891421689) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-12096811500819891421689 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13189312712253541898972735 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G021082E0AtanDown ^ 2)) * q11EdgeS004G021082E0AtanH5)) = N3.frac (13189312712253541898972735) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13189312712253541898972735 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13189312712253541898972735 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G021082E0AtanDown ^ 2)) * q11EdgeS004G021082E0AtanH5)) = q11EdgeS004G021082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G021082E0AtanDown ^ 2) 4 1 q11EdgeS004G021082E0AtanH5 q11EdgeS004G021082E0AtanH4 q11EdgeS004G021082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1637fa8423aa9352 : q11EdgeS004G021082E0AtanH3 = N3.frac (15952424631980099823977218823011203339375859023191) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G021082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082E0AtanH3_exact : hsum (-q11EdgeS004G021082E0AtanDown ^ 2) 3 3 = q11EdgeS004G021082E0AtanH3 := by
  have hBridge1 : q11EdgeS004G021082E0AtanDown = N3.frac (-109985505867) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-109985505867 : Int) * (-109985505867 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12096811500819891421689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G021082E0AtanDown * q11EdgeS004G021082E0AtanDown) = N3.frac (12096811500819891421689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082E0AtanDown ^ 2) = (q11EdgeS004G021082E0AtanDown * q11EdgeS004G021082E0AtanDown) := pow_two q11EdgeS004G021082E0AtanDown
  have hBridge8 : (q11EdgeS004G021082E0AtanDown ^ 2) = N3.frac (12096811500819891421689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G021082E0AtanDown ^ 2)) = N3.frac (-12096811500819891421689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12096811500819891421689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G021082E0AtanH3 = N3.frac (15952424631980099823977218823011203339375859023191) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1637fa8423aa9352
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G021082E0AtanH4 = N3.frac (13189312712253541898972735) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_bb482def62eb1374
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-12096811500819891421689 : Int) * (13189312712253541898972735 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-17727625522833182323330619552558553834199849935 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G021082E0AtanDown ^ 2)) * q11EdgeS004G021082E0AtanH4) = N3.frac (-17727625522833182323330619552558553834199849935) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-17727625522833182323330619552558553834199849935 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15952424631980099823977218823011203339375859023191 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G021082E0AtanDown ^ 2)) * q11EdgeS004G021082E0AtanH4)) = N3.frac (15952424631980099823977218823011203339375859023191) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15952424631980099823977218823011203339375859023191 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15952424631980099823977218823011203339375859023191 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G021082E0AtanDown ^ 2)) * q11EdgeS004G021082E0AtanH4)) = q11EdgeS004G021082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G021082E0AtanDown ^ 2) 3 2 q11EdgeS004G021082E0AtanH4 q11EdgeS004G021082E0AtanH3 q11EdgeS004G021082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f30bf080360125ca : q11EdgeS004G021082E0AtanH2 = N3.frac (135082356619165096400750225641924449669837524054282603810838928960474774757) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G021082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082E0AtanH2_exact : hsum (-q11EdgeS004G021082E0AtanDown ^ 2) 2 4 = q11EdgeS004G021082E0AtanH2 := by
  have hBridge1 : q11EdgeS004G021082E0AtanDown = N3.frac (-109985505867) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-109985505867 : Int) * (-109985505867 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12096811500819891421689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G021082E0AtanDown * q11EdgeS004G021082E0AtanDown) = N3.frac (12096811500819891421689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082E0AtanDown ^ 2) = (q11EdgeS004G021082E0AtanDown * q11EdgeS004G021082E0AtanDown) := pow_two q11EdgeS004G021082E0AtanDown
  have hBridge8 : (q11EdgeS004G021082E0AtanDown ^ 2) = N3.frac (12096811500819891421689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G021082E0AtanDown ^ 2)) = N3.frac (-12096811500819891421689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12096811500819891421689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G021082E0AtanH2 = N3.frac (135082356619165096400750225641924449669837524054282603810838928960474774757) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f30bf080360125ca
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G021082E0AtanH3 = N3.frac (15952424631980099823977218823011203339375859023191) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1637fa8423aa9352
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-12096811500819891421689 : Int) * (15952424631980099823977218823011203339375859023191 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-192973473754099395432736383056055209775747201028011192904949707811389599 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G021082E0AtanDown ^ 2)) * q11EdgeS004G021082E0AtanH3) = N3.frac (-192973473754099395432736383056055209775747201028011192904949707811389599) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-192973473754099395432736383056055209775747201028011192904949707811389599 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135082356619165096400750225641924449669837524054282603810838928960474774757 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G021082E0AtanDown ^ 2)) * q11EdgeS004G021082E0AtanH3)) = N3.frac (135082356619165096400750225641924449669837524054282603810838928960474774757) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135082356619165096400750225641924449669837524054282603810838928960474774757 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135082356619165096400750225641924449669837524054282603810838928960474774757 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G021082E0AtanDown ^ 2)) * q11EdgeS004G021082E0AtanH3)) = q11EdgeS004G021082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G021082E0AtanDown ^ 2) 2 3 q11EdgeS004G021082E0AtanH3 q11EdgeS004G021082E0AtanH2 q11EdgeS004G021082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_75a5af2367fcf238 : q11EdgeS004G021082E0AtanH1 = N3.frac (817452811414224670750224981749462430909186220875932003108748801972321983147245880628448587132068041) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G021082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082E0AtanH1_exact : hsum (-q11EdgeS004G021082E0AtanDown ^ 2) 1 5 = q11EdgeS004G021082E0AtanH1 := by
  have hBridge1 : q11EdgeS004G021082E0AtanDown = N3.frac (-109985505867) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-109985505867 : Int) * (-109985505867 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12096811500819891421689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G021082E0AtanDown * q11EdgeS004G021082E0AtanDown) = N3.frac (12096811500819891421689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082E0AtanDown ^ 2) = (q11EdgeS004G021082E0AtanDown * q11EdgeS004G021082E0AtanDown) := pow_two q11EdgeS004G021082E0AtanDown
  have hBridge8 : (q11EdgeS004G021082E0AtanDown ^ 2) = N3.frac (12096811500819891421689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G021082E0AtanDown ^ 2)) = N3.frac (-12096811500819891421689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12096811500819891421689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G021082E0AtanH1 = N3.frac (817452811414224670750224981749462430909186220875932003108748801972321983147245880628448587132068041) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_75a5af2367fcf238
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G021082E0AtanH2 = N3.frac (135082356619165096400750225641924449669837524054282603810838928960474774757) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f30bf080360125ca
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-12096811500819891421689 : Int) * (135082356619165096400750225641924449669837524054282603810838928960474774757 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-1634065805108570323952791708605044404285006743793104440287405679744203759433577043463938779504573 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G021082E0AtanDown ^ 2)) * q11EdgeS004G021082E0AtanH2) = N3.frac (-1634065805108570323952791708605044404285006743793104440287405679744203759433577043463938779504573) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-1634065805108570323952791708605044404285006743793104440287405679744203759433577043463938779504573 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (817452811414224670750224981749462430909186220875932003108748801972321983147245880628448587132068041 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G021082E0AtanDown ^ 2)) * q11EdgeS004G021082E0AtanH2)) = N3.frac (817452811414224670750224981749462430909186220875932003108748801972321983147245880628448587132068041) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (817452811414224670750224981749462430909186220875932003108748801972321983147245880628448587132068041 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (817452811414224670750224981749462430909186220875932003108748801972321983147245880628448587132068041 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G021082E0AtanDown ^ 2)) * q11EdgeS004G021082E0AtanH2)) = q11EdgeS004G021082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G021082E0AtanDown ^ 2) 1 4 q11EdgeS004G021082E0AtanH2 q11EdgeS004G021082E0AtanH1 q11EdgeS004G021082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_6eac5d89f46a8d2e : q11EdgeS004G021082E0AtanH0 = N3.frac (990870012206628758081385843268228489234422273518176672121167863828408756853030035679045158539629311704811579157061727902677) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G021082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082E0AtanH0_exact : hsum (-q11EdgeS004G021082E0AtanDown ^ 2) 0 6 = q11EdgeS004G021082E0AtanH0 := by
  have hBridge1 : q11EdgeS004G021082E0AtanDown = N3.frac (-109985505867) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-109985505867 : Int) * (-109985505867 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12096811500819891421689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G021082E0AtanDown * q11EdgeS004G021082E0AtanDown) = N3.frac (12096811500819891421689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082E0AtanDown ^ 2) = (q11EdgeS004G021082E0AtanDown * q11EdgeS004G021082E0AtanDown) := pow_two q11EdgeS004G021082E0AtanDown
  have hBridge8 : (q11EdgeS004G021082E0AtanDown ^ 2) = N3.frac (12096811500819891421689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G021082E0AtanDown ^ 2)) = N3.frac (-12096811500819891421689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12096811500819891421689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G021082E0AtanH0 = N3.frac (990870012206628758081385843268228489234422273518176672121167863828408756853030035679045158539629311704811579157061727902677) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6eac5d89f46a8d2e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G021082E0AtanH1 = N3.frac (817452811414224670750224981749462430909186220875932003108748801972321983147245880628448587132068041) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_75a5af2367fcf238
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-12096811500819891421689 : Int) * (817452811414224670750224981749462430909186220875932003108748801972321983147245880628448587132068041 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-3296190856831048936143037952931082382514456721074380318635988439740577623453824253368302473223753398011142052446057047083 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G021082E0AtanDown ^ 2)) * q11EdgeS004G021082E0AtanH1) = N3.frac (-3296190856831048936143037952931082382514456721074380318635988439740577623453824253368302473223753398011142052446057047083) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-3296190856831048936143037952931082382514456721074380318635988439740577623453824253368302473223753398011142052446057047083 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (990870012206628758081385843268228489234422273518176672121167863828408756853030035679045158539629311704811579157061727902677 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G021082E0AtanDown ^ 2)) * q11EdgeS004G021082E0AtanH1)) = N3.frac (990870012206628758081385843268228489234422273518176672121167863828408756853030035679045158539629311704811579157061727902677) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (990870012206628758081385843268228489234422273518176672121167863828408756853030035679045158539629311704811579157061727902677 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (990870012206628758081385843268228489234422273518176672121167863828408756853030035679045158539629311704811579157061727902677 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G021082E0AtanDown ^ 2)) * q11EdgeS004G021082E0AtanH1)) = q11EdgeS004G021082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G021082E0AtanDown ^ 2) 0 5 q11EdgeS004G021082E0AtanH1 q11EdgeS004G021082E0AtanH0 q11EdgeS004G021082E0AtanH1_exact hBridge33
theorem q11EdgeS004G021082E0AtanP0_exact : (q11EdgeS004G021082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G021082E0AtanP0 := by
  have hBridge1 : q11EdgeS004G021082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G021082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_3eba5905acfa0a63 : q11EdgeS004G021082E0AtanP1 = N3.frac (12096811500819891421689) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G021082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082E0AtanP1_exact : (q11EdgeS004G021082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G021082E0AtanP1 := by
  have hBridge1 : q11EdgeS004G021082E0AtanP1 = N3.frac (12096811500819891421689) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3eba5905acfa0a63
  have hBridge2 : q11EdgeS004G021082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G021082E0AtanDown = N3.frac (-109985505867) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-109985505867 : Int) * (-109985505867 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12096811500819891421689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G021082E0AtanDown * q11EdgeS004G021082E0AtanDown) = N3.frac (12096811500819891421689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082E0AtanDown ^ 2) = (q11EdgeS004G021082E0AtanDown * q11EdgeS004G021082E0AtanDown) := pow_two q11EdgeS004G021082E0AtanDown
  have hBridge10 : (q11EdgeS004G021082E0AtanDown ^ 2) = N3.frac (12096811500819891421689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (12096811500819891421689 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12096811500819891421689 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G021082E0AtanP0 * (q11EdgeS004G021082E0AtanDown ^ 2)) = N3.frac (12096811500819891421689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12096811500819891421689 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (12096811500819891421689 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G021082E0AtanP0 * (q11EdgeS004G021082E0AtanDown ^ 2)) = q11EdgeS004G021082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082E0AtanDown ^ 2) 0 q11EdgeS004G021082E0AtanP0 q11EdgeS004G021082E0AtanP1 q11EdgeS004G021082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_697055bfb97746ce : q11EdgeS004G021082E0AtanP2 = N3.frac (146332848486368393957949911190359209619612721) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G021082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082E0AtanP2_exact : (q11EdgeS004G021082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G021082E0AtanP2 := by
  have hBridge1 : q11EdgeS004G021082E0AtanP2 = N3.frac (146332848486368393957949911190359209619612721) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_697055bfb97746ce
  have hBridge2 : q11EdgeS004G021082E0AtanP1 = N3.frac (12096811500819891421689) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3eba5905acfa0a63
  have hBridge3 : q11EdgeS004G021082E0AtanDown = N3.frac (-109985505867) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-109985505867 : Int) * (-109985505867 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12096811500819891421689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G021082E0AtanDown * q11EdgeS004G021082E0AtanDown) = N3.frac (12096811500819891421689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082E0AtanDown ^ 2) = (q11EdgeS004G021082E0AtanDown * q11EdgeS004G021082E0AtanDown) := pow_two q11EdgeS004G021082E0AtanDown
  have hBridge10 : (q11EdgeS004G021082E0AtanDown ^ 2) = N3.frac (12096811500819891421689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12096811500819891421689 : Int) * (12096811500819891421689 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (146332848486368393957949911190359209619612721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G021082E0AtanP1 * (q11EdgeS004G021082E0AtanDown ^ 2)) = N3.frac (146332848486368393957949911190359209619612721) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (146332848486368393957949911190359209619612721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (146332848486368393957949911190359209619612721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G021082E0AtanP1 * (q11EdgeS004G021082E0AtanDown ^ 2)) = q11EdgeS004G021082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082E0AtanDown ^ 2) 1 q11EdgeS004G021082E0AtanP1 q11EdgeS004G021082E0AtanP2 q11EdgeS004G021082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b881a4959c71f859 : q11EdgeS004G021082E0AtanP3 = N3.frac (1770160884517635828452348616370295166427156691624710138718279705769) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G021082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082E0AtanP3_exact : (q11EdgeS004G021082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G021082E0AtanP3 := by
  have hBridge1 : q11EdgeS004G021082E0AtanP3 = N3.frac (1770160884517635828452348616370295166427156691624710138718279705769) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b881a4959c71f859
  have hBridge2 : q11EdgeS004G021082E0AtanP2 = N3.frac (146332848486368393957949911190359209619612721) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_697055bfb97746ce
  have hBridge3 : q11EdgeS004G021082E0AtanDown = N3.frac (-109985505867) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-109985505867 : Int) * (-109985505867 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12096811500819891421689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G021082E0AtanDown * q11EdgeS004G021082E0AtanDown) = N3.frac (12096811500819891421689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082E0AtanDown ^ 2) = (q11EdgeS004G021082E0AtanDown * q11EdgeS004G021082E0AtanDown) := pow_two q11EdgeS004G021082E0AtanDown
  have hBridge10 : (q11EdgeS004G021082E0AtanDown ^ 2) = N3.frac (12096811500819891421689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (146332848486368393957949911190359209619612721 : Int) * (12096811500819891421689 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1770160884517635828452348616370295166427156691624710138718279705769 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G021082E0AtanP2 * (q11EdgeS004G021082E0AtanDown ^ 2)) = N3.frac (1770160884517635828452348616370295166427156691624710138718279705769) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1770160884517635828452348616370295166427156691624710138718279705769 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1770160884517635828452348616370295166427156691624710138718279705769 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G021082E0AtanP2 * (q11EdgeS004G021082E0AtanDown ^ 2)) = q11EdgeS004G021082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082E0AtanDown ^ 2) 2 q11EdgeS004G021082E0AtanP2 q11EdgeS004G021082E0AtanP3 q11EdgeS004G021082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_903847afc5ec4007 : q11EdgeS004G021082E0AtanP4 = N3.frac (21413302546134448766659820132900234251297336342418273652768034559839318295715302025023841) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G021082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082E0AtanP4_exact : (q11EdgeS004G021082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G021082E0AtanP4 := by
  have hBridge1 : q11EdgeS004G021082E0AtanP4 = N3.frac (21413302546134448766659820132900234251297336342418273652768034559839318295715302025023841) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_903847afc5ec4007
  have hBridge2 : q11EdgeS004G021082E0AtanP3 = N3.frac (1770160884517635828452348616370295166427156691624710138718279705769) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b881a4959c71f859
  have hBridge3 : q11EdgeS004G021082E0AtanDown = N3.frac (-109985505867) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-109985505867 : Int) * (-109985505867 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12096811500819891421689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G021082E0AtanDown * q11EdgeS004G021082E0AtanDown) = N3.frac (12096811500819891421689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082E0AtanDown ^ 2) = (q11EdgeS004G021082E0AtanDown * q11EdgeS004G021082E0AtanDown) := pow_two q11EdgeS004G021082E0AtanDown
  have hBridge10 : (q11EdgeS004G021082E0AtanDown ^ 2) = N3.frac (12096811500819891421689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1770160884517635828452348616370295166427156691624710138718279705769 : Int) * (12096811500819891421689 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (21413302546134448766659820132900234251297336342418273652768034559839318295715302025023841 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G021082E0AtanP3 * (q11EdgeS004G021082E0AtanDown ^ 2)) = N3.frac (21413302546134448766659820132900234251297336342418273652768034559839318295715302025023841) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21413302546134448766659820132900234251297336342418273652768034559839318295715302025023841 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (21413302546134448766659820132900234251297336342418273652768034559839318295715302025023841 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G021082E0AtanP3 * (q11EdgeS004G021082E0AtanDown ^ 2)) = q11EdgeS004G021082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082E0AtanDown ^ 2) 3 q11EdgeS004G021082E0AtanP3 q11EdgeS004G021082E0AtanP4 q11EdgeS004G021082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e3bea5f869e4df39 : q11EdgeS004G021082E0AtanP5 = N3.frac (259032684510615063454298185482234134596384106169430616119395492997322738697170210283156295077460317651609487449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G021082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082E0AtanP5_exact : (q11EdgeS004G021082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G021082E0AtanP5 := by
  have hBridge1 : q11EdgeS004G021082E0AtanP5 = N3.frac (259032684510615063454298185482234134596384106169430616119395492997322738697170210283156295077460317651609487449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e3bea5f869e4df39
  have hBridge2 : q11EdgeS004G021082E0AtanP4 = N3.frac (21413302546134448766659820132900234251297336342418273652768034559839318295715302025023841) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_903847afc5ec4007
  have hBridge3 : q11EdgeS004G021082E0AtanDown = N3.frac (-109985505867) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-109985505867 : Int) * (-109985505867 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12096811500819891421689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G021082E0AtanDown * q11EdgeS004G021082E0AtanDown) = N3.frac (12096811500819891421689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082E0AtanDown ^ 2) = (q11EdgeS004G021082E0AtanDown * q11EdgeS004G021082E0AtanDown) := pow_two q11EdgeS004G021082E0AtanDown
  have hBridge10 : (q11EdgeS004G021082E0AtanDown ^ 2) = N3.frac (12096811500819891421689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (21413302546134448766659820132900234251297336342418273652768034559839318295715302025023841 : Int) * (12096811500819891421689 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (259032684510615063454298185482234134596384106169430616119395492997322738697170210283156295077460317651609487449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G021082E0AtanP4 * (q11EdgeS004G021082E0AtanDown ^ 2)) = N3.frac (259032684510615063454298185482234134596384106169430616119395492997322738697170210283156295077460317651609487449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (259032684510615063454298185482234134596384106169430616119395492997322738697170210283156295077460317651609487449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (259032684510615063454298185482234134596384106169430616119395492997322738697170210283156295077460317651609487449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G021082E0AtanP4 * (q11EdgeS004G021082E0AtanDown ^ 2)) = q11EdgeS004G021082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082E0AtanDown ^ 2) 4 q11EdgeS004G021082E0AtanP4 q11EdgeS004G021082E0AtanP5 q11EdgeS004G021082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a97e3a1263a81a02 : q11EdgeS004G021082E0AtanP6 = N3.frac (3133469557076258847634510408157986411650849078593783170531166756499957545604257601311893265940691463382891573501028507963601211881361) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G021082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082E0AtanP6_exact : (q11EdgeS004G021082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G021082E0AtanP6 := by
  have hBridge1 : q11EdgeS004G021082E0AtanP6 = N3.frac (3133469557076258847634510408157986411650849078593783170531166756499957545604257601311893265940691463382891573501028507963601211881361) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a97e3a1263a81a02
  have hBridge2 : q11EdgeS004G021082E0AtanP5 = N3.frac (259032684510615063454298185482234134596384106169430616119395492997322738697170210283156295077460317651609487449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e3bea5f869e4df39
  have hBridge3 : q11EdgeS004G021082E0AtanDown = N3.frac (-109985505867) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-109985505867 : Int) * (-109985505867 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12096811500819891421689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G021082E0AtanDown * q11EdgeS004G021082E0AtanDown) = N3.frac (12096811500819891421689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082E0AtanDown ^ 2) = (q11EdgeS004G021082E0AtanDown * q11EdgeS004G021082E0AtanDown) := pow_two q11EdgeS004G021082E0AtanDown
  have hBridge10 : (q11EdgeS004G021082E0AtanDown ^ 2) = N3.frac (12096811500819891421689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (259032684510615063454298185482234134596384106169430616119395492997322738697170210283156295077460317651609487449 : Int) * (12096811500819891421689 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (3133469557076258847634510408157986411650849078593783170531166756499957545604257601311893265940691463382891573501028507963601211881361 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G021082E0AtanP5 * (q11EdgeS004G021082E0AtanDown ^ 2)) = N3.frac (3133469557076258847634510408157986411650849078593783170531166756499957545604257601311893265940691463382891573501028507963601211881361) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3133469557076258847634510408157986411650849078593783170531166756499957545604257601311893265940691463382891573501028507963601211881361 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (3133469557076258847634510408157986411650849078593783170531166756499957545604257601311893265940691463382891573501028507963601211881361 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G021082E0AtanP5 * (q11EdgeS004G021082E0AtanDown ^ 2)) = q11EdgeS004G021082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082E0AtanDown ^ 2) 5 q11EdgeS004G021082E0AtanP5 q11EdgeS004G021082E0AtanP6 q11EdgeS004G021082E0AtanP5_exact hBridge19
def q11EdgeS004G021082E0AtanSeries : QI := ⟨((-1712754617954868030650628412133577641270449850063680060413358151544286185985226292730553014723865523303127254427396344000978812750408544566268131212921827656187 : Rat) / (5005 * 2 ^ 520)), ((-1712754617938978309255844385911196001735587590463469348040683280710316725645142703468176760639422054447847018873332059616361136483643090461663187524876292685317 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS004G021082E0AtanShifted : QI := ⟨((596267705257733421361375368856052723934368320297572420665326097889256908378607285736008289049805019332163261458414828556070389415494151752936709394181908765345291147193306357 : Rat) / (477313995361328125 * 2 ^ 520)), ((119253541051849756656383868600900686280606201640956590359011486375347759279769103365863692338710395481837104444980763379832248817509357292875604083254846907183036930187076559 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS004G021082E0AtanPositive : QI := ⟨((395443636247272397343015434240552612762270083113086222038494787550710399702113155580994217610175990106755713910527083162617289303818022605060035294047707407116627952749501489 : Rat) / (95462799072265625 * 2 ^ 520)), ((1977218181237877348643812805347473866309721110688952708200627418461256656166485945646941835520129606684396213725169979309447395118171966814442053676836941002268987907781997323 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS004G021082E0AtanValue : QI := ⟨((1326943734183 : Rat) / 1099511627776), ((1326943734185 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_6f3af60e8cde39a1 : q11EdgeS004G021082E0AtanSeries.lo = N3.frac (-1712754617954868030650628412133577641270449850063680060413358151544286185985226292730553014723865523303127254427396344000978812750408544566268131212921827656187) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G021082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9e040a3a87d59880 : q11EdgeS004G021082E0AtanSeries.hi = N3.frac (-1712754617938978309255844385911196001735587590463469348040683280710316725645142703468176760639422054447847018873332059616361136483643090461663187524876292685317) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G021082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082E0AtanSeries_exact : atser q11EdgeS004G021082E0AtanRatio = q11EdgeS004G021082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G021082E0AtanRatio q11EdgeS004G021082E0AtanDown q11EdgeS004G021082E0AtanUp q11EdgeS004G021082E0AtanH0 q11EdgeS004G021082E0AtanP6 q11EdgeS004G021082E0AtanSeries
    q11EdgeS004G021082E0AtanDown_exact q11EdgeS004G021082E0AtanUp_exact q11EdgeS004G021082E0AtanH0_exact q11EdgeS004G021082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G021082E0AtanDown = N3.frac (-109985505867) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G021082E0AtanUp = N3.frac (-54992752933) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G021082E0AtanH0 = N3.frac (990870012206628758081385843268228489234422273518176672121167863828408756853030035679045158539629311704811579157061727902677) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6eac5d89f46a8d2e
  have hBridge7 : q11EdgeS004G021082E0AtanP6 = N3.frac (3133469557076258847634510408157986411650849078593783170531166756499957545604257601311893265940691463382891573501028507963601211881361) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a97e3a1263a81a02
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-109985505867 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 109985505866 rfl
  have hBridge11 : q11EdgeS004G021082E0AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-109985505867 : Int) * (990870012206628758081385843268228489234422273518176672121167863828408756853030035679045158539629311704811579157061727902677 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (-108981339540986528888251186328268486957389097302388899102725243421991308408133111445904840613518344814514725711508547588721038788505959 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G021082E0AtanDown * q11EdgeS004G021082E0AtanH0) = N3.frac (-108981339540986528888251186328268486957389097302388899102725243421991308408133111445904840613518344814514725711508547588721038788505959) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G021082E0AtanDown) = N3.frac (109985505867) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-109985505867) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (109985505867 : Int) * (3133469557076258847634510408157986411650849078593783170531166756499957545604257601311893265940691463382891573501028507963601211881361 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (344636234353876758852916103568132779141530738489208083012181502803381441017307994469268583697997712219935836824722232693164917311825740373444987 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G021082E0AtanDown) * q11EdgeS004G021082E0AtanP6) = N3.frac (344636234353876758852916103568132779141530738489208083012181502803381441017307994469268583697997712219935836824722232693164917311825740373444987) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (344636234353876758852916103568132779141530738489208083012181502803381441017307994469268583697997712219935836824722232693164917311825740373444987 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (344636234353876758852916103568132779141530738489208083012181502803381441017307994469268583697997712219935836824722232693164917311825740373444987 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G021082E0AtanDown) * q11EdgeS004G021082E0AtanP6) / (13 : Rat)) = N3.frac (344636234353876758852916103568132779141530738489208083012181502803381441017307994469268583697997712219935836824722232693164917311825740373444987) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-108981339540986528888251186328268486957389097302388899102725243421991308408133111445904840613518344814514725711508547588721038788505959 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (344636234353876758852916103568132779141530738489208083012181502803381441017307994469268583697997712219935836824722232693164917311825740373444987 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1712754617954868030650628412133577641270449850063680060413358151544286185985226292730553014723865523303127254427396344000978812750408544566268131212921827656187 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G021082E0AtanDown * q11EdgeS004G021082E0AtanH0) - (((-q11EdgeS004G021082E0AtanDown) * q11EdgeS004G021082E0AtanP6) / (13 : Rat))) = N3.frac (-1712754617954868030650628412133577641270449850063680060413358151544286185985226292730553014723865523303127254427396344000978812750408544566268131212921827656187) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-108981339540986528888251186328268486957389097302388899102725243421991308408133111445904840613518344814514725711508547588721038788505959 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (344636234353876758852916103568132779141530738489208083012181502803381441017307994469268583697997712219935836824722232693164917311825740373444987 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1712754617954602660750175927029260895870702387823741081744721461320366806228067689020969687568124186493679796188986993406623776631234807579938025392834275016197 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G021082E0AtanDown * q11EdgeS004G021082E0AtanH0) + (((-q11EdgeS004G021082E0AtanDown) * q11EdgeS004G021082E0AtanP6) / (13 : Rat))) = N3.frac (-1712754617954602660750175927029260895870702387823741081744721461320366806228067689020969687568124186493679796188986993406623776631234807579938025392834275016197) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-54992752933 : Int) * 1099511627776 - (-109985505867 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G021082E0AtanUp - q11EdgeS004G021082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-1712754617954602660750175927029260895870702387823741081744721461320366806228067689020969687568124186493679796188986993406623776631234807579938025392834275016197 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1712754617938978309255844385911196001735587590463469348040683280710316725645142703468176760639422054447847018873332059616361136483643090461663187524876292685317 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G021082E0AtanDown * q11EdgeS004G021082E0AtanH0) + (((-q11EdgeS004G021082E0AtanDown) * q11EdgeS004G021082E0AtanP6) / (13 : Rat))) + (q11EdgeS004G021082E0AtanUp - q11EdgeS004G021082E0AtanDown)) = N3.frac (-1712754617938978309255844385911196001735587590463469348040683280710316725645142703468176760639422054447847018873332059616361136483643090461663187524876292685317) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G021082E0AtanSeries.lo = N3.frac (-1712754617954868030650628412133577641270449850063680060413358151544286185985226292730553014723865523303127254427396344000978812750408544566268131212921827656187) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6f3af60e8cde39a1
  have hBridge53 : q11EdgeS004G021082E0AtanSeries.hi = N3.frac (-1712754617938978309255844385911196001735587590463469348040683280710316725645142703468176760639422054447847018873332059616361136483643090461663187524876292685317) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9e040a3a87d59880
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-1712754617954868030650628412133577641270449850063680060413358151544286185985226292730553014723865523303127254427396344000978812750408544566268131212921827656187 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-1712754617954868030650628412133577641270449850063680060413358151544286185985226292730553014723865523303127254427396344000978812750408544566268131212921827656187 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G021082E0AtanDown * q11EdgeS004G021082E0AtanH0) - (((-q11EdgeS004G021082E0AtanDown) * q11EdgeS004G021082E0AtanP6) / (13 : Rat))) = q11EdgeS004G021082E0AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-1712754617938978309255844385911196001735587590463469348040683280710316725645142703468176760639422054447847018873332059616361136483643090461663187524876292685317 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-1712754617938978309255844385911196001735587590463469348040683280710316725645142703468176760639422054447847018873332059616361136483643090461663187524876292685317 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G021082E0AtanDown * q11EdgeS004G021082E0AtanH0) + (((-q11EdgeS004G021082E0AtanDown) * q11EdgeS004G021082E0AtanP6) / (13 : Rat))) + (q11EdgeS004G021082E0AtanUp - q11EdgeS004G021082E0AtanDown)) = q11EdgeS004G021082E0AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_3857cd27bcea6268 : q11EdgeS004G021082E0AtanShifted.lo = N3.frac (596267705257733421361375368856052723934368320297572420665326097889256908378607285736008289049805019332163261458414828556070389415494151752936709394181908765345291147193306357) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G021082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b5b193fdaed6dfd5 : q11EdgeS004G021082E0AtanShifted.hi = N3.frac (119253541051849756656383868600900686280606201640956590359011486375347759279769103365863692338710395481837104444980763379832248817509357292875604083254846907183036930187076559) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G021082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082E0AtanShifted_exact : atanS q11EdgeS004G021082E0AtanReduced = q11EdgeS004G021082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G021082E0AtanReduced q11EdgeS004G021082E0AtanRatio q11EdgeS004G021082E0AtanIndex q11EdgeS004G021082E0AtanSeries q11EdgeS004G021082E0AtanShifted
    q11EdgeS004G021082E0AtanIndex_exact q11EdgeS004G021082E0AtanRatio_exact q11EdgeS004G021082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G021082E0AtanSeries.lo = N3.frac (-1712754617954868030650628412133577641270449850063680060413358151544286185985226292730553014723865523303127254427396344000978812750408544566268131212921827656187) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6f3af60e8cde39a1
  have hBridge9 : q11EdgeS004G021082E0AtanSeries.hi = N3.frac (-1712754617938978309255844385911196001735587590463469348040683280710316725645142703468176760639422054447847018873332059616361136483643090461663187524876292685317) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9e040a3a87d59880
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((463647609000806116214 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-1712754617954868030650628412133577641270449850063680060413358151544286185985226292730553014723865523303127254427396344000978812750408544566268131212921827656187 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (596267705257733421361375368856052723934368320297572420665326097889256908378607285736008289049805019332163261458414828556070389415494151752936709394181908765345291147193306357 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G021082E0AtanSeries.lo) = N3.frac (596267705257733421361375368856052723934368320297572420665326097889256908378607285736008289049805019332163261458414828556070389415494151752936709394181908765345291147193306357) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt18 : ((463647609000806116215 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-1712754617938978309255844385911196001735587590463469348040683280710316725645142703468176760639422054447847018873332059616361136483643090461663187524876292685317 : Int) * 1000000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (119253541051849756656383868600900686280606201640956590359011486375347759279769103365863692338710395481837104444980763379832248817509357292875604083254846907183036930187076559 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G021082E0AtanSeries.hi) = N3.frac (119253541051849756656383868600900686280606201640956590359011486375347759279769103365863692338710395481837104444980763379832248817509357292875604083254846907183036930187076559) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G021082E0AtanShifted.lo = N3.frac (596267705257733421361375368856052723934368320297572420665326097889256908378607285736008289049805019332163261458414828556070389415494151752936709394181908765345291147193306357) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3857cd27bcea6268
  have hBridge21 : q11EdgeS004G021082E0AtanShifted.hi = N3.frac (119253541051849756656383868600900686280606201640956590359011486375347759279769103365863692338710395481837104444980763379832248817509357292875604083254846907183036930187076559) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b5b193fdaed6dfd5
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (596267705257733421361375368856052723934368320297572420665326097889256908378607285736008289049805019332163261458414828556070389415494151752936709394181908765345291147193306357 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (596267705257733421361375368856052723934368320297572420665326097889256908378607285736008289049805019332163261458414828556070389415494151752936709394181908765345291147193306357 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G021082E0AtanSeries.lo) = q11EdgeS004G021082E0AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt27 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt28 : (119253541051849756656383868600900686280606201640956590359011486375347759279769103365863692338710395481837104444980763379832248817509357292875604083254846907183036930187076559 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (119253541051849756656383868600900686280606201640956590359011486375347759279769103365863692338710395481837104444980763379832248817509357292875604083254846907183036930187076559 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G021082E0AtanSeries.hi) = q11EdgeS004G021082E0AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G021082E0AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_5b37f1bfc18258ee : q11EdgeS004G021082E0AtanPositive.lo = N3.frac (395443636247272397343015434240552612762270083113086222038494787550710399702113155580994217610175990106755713910527083162617289303818022605060035294047707407116627952749501489) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G021082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c22f45c427fb9db2 : q11EdgeS004G021082E0AtanPositive.hi = N3.frac (1977218181237877348643812805347473866309721110688952708200627418461256656166485945646941835520129606684396213725169979309447395118171966814442053676836941002268987907781997323) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G021082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082E0AtanPositive_exact : atanP q11EdgeS004G021082E0AtanMagnitude = q11EdgeS004G021082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G021082E0AtanMagnitude q11EdgeS004G021082E0AtanReduced q11EdgeS004G021082E0AtanShifted q11EdgeS004G021082E0AtanPositive
    q11EdgeS004G021082E0AtanReduced_exact q11EdgeS004G021082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G021082E0AtanMagnitude = N3.frac (2978505142607437752289) (1134563147525000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1134563147525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1134563147524999999999 rfl
  have hInt7 : (1 : Int) * 1134563147525000000000 < (2978505142607437752289 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1843941995082437752288 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G021082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G021082E0AtanShifted.lo = N3.frac (596267705257733421361375368856052723934368320297572420665326097889256908378607285736008289049805019332163261458414828556070389415494151752936709394181908765345291147193306357) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3857cd27bcea6268
  have hBridge24 : q11EdgeS004G021082E0AtanShifted.hi = N3.frac (119253541051849756656383868600900686280606201640956590359011486375347759279769103365863692338710395481837104444980763379832248817509357292875604083254846907183036930187076559) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b5b193fdaed6dfd5
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) - (119253541051849756656383868600900686280606201640956590359011486375347759279769103365863692338710395481837104444980763379832248817509357292875604083254846907183036930187076559 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (395443636247272397343015434240552612762270083113086222038494787550710399702113155580994217610175990106755713910527083162617289303818022605060035294047707407116627952749501489 : Int) * 100000000000000000000 * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G021082E0AtanShifted.hi) = N3.frac (395443636247272397343015434240552612762270083113086222038494787550710399702113155580994217610175990106755713910527083162617289303818022605060035294047707407116627952749501489) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (596267705257733421361375368856052723934368320297572420665326097889256908378607285736008289049805019332163261458414828556070389415494151752936709394181908765345291147193306357 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1977218181237877348643812805347473866309721110688952708200627418461256656166485945646941835520129606684396213725169979309447395118171966814442053676836941002268987907781997323 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G021082E0AtanShifted.lo) = N3.frac (1977218181237877348643812805347473866309721110688952708200627418461256656166485945646941835520129606684396213725169979309447395118171966814442053676836941002268987907781997323) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G021082E0AtanPositive.lo = N3.frac (395443636247272397343015434240552612762270083113086222038494787550710399702113155580994217610175990106755713910527083162617289303818022605060035294047707407116627952749501489) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5b37f1bfc18258ee
  have hBridge46 : q11EdgeS004G021082E0AtanPositive.hi = N3.frac (1977218181237877348643812805347473866309721110688952708200627418461256656166485945646941835520129606684396213725169979309447395118171966814442053676836941002268987907781997323) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c22f45c427fb9db2
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (395443636247272397343015434240552612762270083113086222038494787550710399702113155580994217610175990106755713910527083162617289303818022605060035294047707407116627952749501489 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (395443636247272397343015434240552612762270083113086222038494787550710399702113155580994217610175990106755713910527083162617289303818022605060035294047707407116627952749501489 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G021082E0AtanShifted.hi) = q11EdgeS004G021082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (1977218181237877348643812805347473866309721110688952708200627418461256656166485945646941835520129606684396213725169979309447395118171966814442053676836941002268987907781997323 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1977218181237877348643812805347473866309721110688952708200627418461256656166485945646941835520129606684396213725169979309447395118171966814442053676836941002268987907781997323 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G021082E0AtanShifted.lo) = q11EdgeS004G021082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G021082E0AtanValue_exact : atanI q11EdgeS004G021082E0AtanArgument = q11EdgeS004G021082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G021082E0AtanArgument q11EdgeS004G021082E0AtanMagnitude q11EdgeS004G021082E0AtanPositive q11EdgeS004G021082E0AtanValue
    q11EdgeS004G021082E0AtanMagnitude_exact q11EdgeS004G021082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G021082E0AtanArgument = N3.frac (2978505142607437752289) (1134563147525000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1134563147525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1134563147524999999999 rfl
  have hInt7 : (0 : Int) * 1134563147525000000000 ≤ (2978505142607437752289 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2978505142607437752289 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G021082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G021082E0AtanPositive.lo = N3.frac (395443636247272397343015434240552612762270083113086222038494787550710399702113155580994217610175990106755713910527083162617289303818022605060035294047707407116627952749501489) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5b37f1bfc18258ee
  have hBridge10 : q11EdgeS004G021082E0AtanPositive.hi = N3.frac (1977218181237877348643812805347473866309721110688952708200627418461256656166485945646941835520129606684396213725169979309447395118171966814442053676836941002268987907781997323) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c22f45c427fb9db2
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1326943734183 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (395443636247272397343015434240552612762270083113086222038494787550710399702113155580994217610175990106755713910527083162617289303818022605060035294047707407116627952749501489 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 104097113445500896228765217528065361435917400808548942576745151888669123072546835099814249544207051700492481687757154888389485587065090223939930243911146203786796942925758464 rfl
  have hInt13 : (395443636247272397343015434240552612762270083113086222038494787550710399702113155580994217610175990106755713910527083162617289303818022605060035294047707407116627952749501489 : Int) * 1099511627776 < ((1326943734183 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 223569286404902904959555071124377313700968468000361842850532314057753869947561087844001086697615954430311275393411608219633161793178037620698255367785391396213203057074241535 rfl
  have hBridge14 : (rdn q11EdgeS004G021082E0AtanPositive.lo) = N3.frac (1326943734183) 1099511627776 := root129_rdn_cert (1326943734183 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1326943734185 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (1977218181237877348643812805347473866309721110688952708200627418461256656166485945646941835520129606684396213725169979309447395118171966814442053676836941002268987907781997323 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 548311628909381483228804640132924014615015271435743678715899033628834807343417464870116506005816399778282124538398405517790069797128693531831716495445211889444454360204443647 rfl
  have hInt17 : (1977218181237877348643812805347473866309721110688952708200627418461256656166485945646941835520129606684396213725169979309447395118171966814442053676836941002268987907781997323 : Int) * 1099511627776 ≤ (1326943734185 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1090020370342637522712796803129289361069414072608810248420488296103280157757122149848960175203298630875736660867445410022323167104086945691359211563037476110555545639795556352 rfl
  have hBridge18 : (rup q11EdgeS004G021082E0AtanPositive.hi) = N3.frac (1326943734185) 1099511627776 := root129_rup_cert (1326943734185 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G021082E0AtanValue.lo = N3.frac (1326943734183) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G021082E0AtanValue.hi = N3.frac (1326943734185) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1326943734183 : Int) * 1099511627776 = (1326943734183 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G021082E0AtanPositive.lo) = q11EdgeS004G021082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1326943734185 : Int) * 1099511627776 = (1326943734185 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G021082E0AtanPositive.hi) = q11EdgeS004G021082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G021082E0 : EV := ⟨⟨((282821652479 : Rat) / 549755813888), ((565643304963 : Rat) / 1099511627776)⟩, ⟨((108591779903 : Rat) / 137438953472), ((868734239225 : Rat) / 1099511627776)⟩, ⟨((1326943734183 : Rat) / 1099511627776), ((1326943734185 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G021082E0AtU_exact : edge q11EdgeS004G021082E0U q11EdgeS004G021082Y = q11EdgeS004G021082E0 := by
  refine q11Edge082_exact q11EdgeS004G021082E0U q11EdgeS004G021082Y q11EdgeS004G021082E0LogArgument q11EdgeS004G021082E0AtanArgument q11EdgeS004G021082E0LogValue q11EdgeS004G021082E0AtanValue q11EdgeS004G021082E0
    q11EdgeS004G021082E0LogArgument_exact q11EdgeS004G021082E0AtanArgument_exact q11EdgeS004G021082E0LogValue_exact q11EdgeS004G021082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G021082E0U = N3.frac (2978505142607437752289) (1446370555210134805000) := rfl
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
  have hInt18 : (0 : Int) * 1446370555210134805000 ≤ (2978505142607437752289 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2978505142607437752289 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G021082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (289274111042026961 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 289274111042026960 rfl
  have hInt22 : (0 : Int) * 289274111042026961 ≤ (226912629505000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 226912629505000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G021082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G021082E0LogValue.lo = N3.frac (108591779903) (68719476736) := rfl
  have hBridge25 : q11EdgeS004G021082E0LogValue.hi = N3.frac (868734239225) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (108591779903 : Int) * (137438953472 : Int) = (108591779903 : Int) * 2 * 68719476736 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082E0LogValue.lo) = N3.frac (108591779903) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (868734239225 : Int) * (1099511627776 : Int) = (868734239225 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082E0LogValue.hi) = N3.frac (868734239225) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G021082E0AtanValue.lo = N3.frac (1326943734183) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G021082E0AtanValue.hi = N3.frac (1326943734185) (1099511627776) := rfl
  have hInt38 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((108591779903 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-28847173569 : Int) * 137438953472 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082E0LogValue.lo) - (1 : Rat)) = N3.frac (-28847173569) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1446370555210134805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (198787655440796524647242792960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2978505142607437752289 : Int) * (-28847173569 : Int) * (198787655440796524647242792960000 : Int) = (-85921454824955854070644010049441 : Int) * 1446370555210134805000 * 137438953472 := rfl
  have hBridge47 : (q11EdgeS004G021082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082E0LogValue.lo) - (1 : Rat))) = N3.frac (-85921454824955854070644010049441) (198787655440796524647242792960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (289274111042026961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4969691386019913116181069824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (226912629505000000 : Int) * (1326943734183 : Int) * (4969691386019913116181069824 : Int) = (4704692061385129419834609375 : Int) * 289274111042026961 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G021082Y * q11EdgeS004G021082E0AtanValue.lo) = N3.frac (4704692061385129419834609375) (4969691386019913116181069824) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (198787655440796524647242792960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4969691386019913116181069824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (198787655440796524647242792960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-85921454824955854070644010049441 : Int) * 4969691386019913116181069824 + (4704692061385129419834609375 : Int) * 198787655440796524647242792960000) * (198787655440796524647242792960000 : Int) = (102266227630449322722740364950559 : Int) * 198787655440796524647242792960000 * 4969691386019913116181069824 := rfl
  have hBridge57 : ((q11EdgeS004G021082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS004G021082Y * q11EdgeS004G021082E0AtanValue.lo)) = N3.frac (102266227630449322722740364950559) (198787655440796524647242792960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((868734239225 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-230777388551 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082E0LogValue.hi) - (1 : Rat)) = N3.frac (-230777388551) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1446370555210134805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1590301243526372197177942343680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2978505142607437752289 : Int) * (-230777388551 : Int) * (1590301243526372197177942343680000 : Int) = (-687371638596668327422544642643239 : Int) * 1446370555210134805000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G021082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082E0LogValue.hi) - (1 : Rat))) = N3.frac (-687371638596668327422544642643239) (1590301243526372197177942343680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (289274111042026961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4969691386019913116181069824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (226912629505000000 : Int) * (1326943734185 : Int) * (4969691386019913116181069824 : Int) = (4704692061392220439506640625 : Int) * 289274111042026961 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G021082Y * q11EdgeS004G021082E0AtanValue.hi) = N3.frac (4704692061392220439506640625) (4969691386019913116181069824) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1590301243526372197177942343680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4969691386019913116181069824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1590301243526372197177942343680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-687371638596668327422544642643239 : Int) * 4969691386019913116181069824 + (4704692061392220439506640625 : Int) * 1590301243526372197177942343680000) * (1590301243526372197177942343680000 : Int) = (818129821048842213219580357356761 : Int) * 1590301243526372197177942343680000 * 4969691386019913116181069824 := rfl
  have hBridge77 : ((q11EdgeS004G021082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS004G021082Y * q11EdgeS004G021082E0AtanValue.hi)) = N3.frac (818129821048842213219580357356761) (1590301243526372197177942343680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (198787655440796524647242792960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (565643304958 : Int) * 198787655440796524647242792960000 ≤ (102266227630449322722740364950559 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 81985703690084486068488355446784 rfl
  have hInt80 : (102266227630449322722740364950559 : Int) * 1099511627776 < ((565643304958 : Int)+1) * 198787655440796524647242792960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116801951750712038578754437513215 rfl
  have hBridge81 : (rdn ((q11EdgeS004G021082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS004G021082Y * q11EdgeS004G021082E0AtanValue.lo))) = N3.frac (565643304958) 1099511627776 := root129_rdn_cert (565643304958 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1590301243526372197177942343680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((565643304963 : Int)-1) * 1590301243526372197177942343680000 < (818129821048842213219580357356761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64512439402427547128810528833535 rfl
  have hInt84 : (818129821048842213219580357356761 : Int) * 1099511627776 ≤ (565643304963 : Int) * 1590301243526372197177942343680000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1525788804123944650049131814846464 rfl
  have hBridge85 : (rup ((q11EdgeS004G021082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS004G021082Y * q11EdgeS004G021082E0AtanValue.hi))) = N3.frac (565643304963) 1099511627776 := root129_rup_cert (565643304963 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G021082E0.g.lo = N3.frac (282821652479) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (565643304958 : Int) * 549755813888 = (282821652479 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G021082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS004G021082Y * q11EdgeS004G021082E0AtanValue.lo))) = q11EdgeS004G021082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G021082E0.g.hi = N3.frac (565643304963) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (565643304963 : Int) * 1099511627776 = (565643304963 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G021082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS004G021082Y * q11EdgeS004G021082E0AtanValue.hi))) = q11EdgeS004G021082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G021082E0.l.lo = N3.frac (108591779903) (137438953472) := rfl
  have hInt97 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (108591779903 : Int) * 137438953472 = (108591779903 : Int) * 137438953472 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082E0LogValue.lo) = q11EdgeS004G021082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G021082E0.l.hi = N3.frac (868734239225) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (868734239225 : Int) * 1099511627776 = (868734239225 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082E0LogValue.hi) = q11EdgeS004G021082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G021082E0.a.lo = N3.frac (1326943734183) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1326943734183 : Int) * 1099511627776 = (1326943734183 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G021082E0AtanValue.lo = q11EdgeS004G021082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G021082E0.a.hi = N3.frac (1326943734185) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1326943734185 : Int) * 1099511627776 = (1326943734185 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G021082E0AtanValue.hi = q11EdgeS004G021082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G021082E0_exact : edge (q11EdgeS004G021082X) q11EdgeS004G021082Y = q11EdgeS004G021082E0 := by
  rw [q11EdgeS004G021082E0U_exact]
  exact q11EdgeS004G021082E0AtU_exact

end Li2Lean.P0.Q11Data
end
