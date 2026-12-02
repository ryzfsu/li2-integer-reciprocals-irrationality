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
def q11EdgeS004G021082F04U : Rat := ((9487172641053044374789 : Rat) / 1446370555210134805000)
def q11EdgeS004G021082F04LogArgument : Rat := ((91293678256867232077142740601194755898794521 : Rat) / 2091987782978873614109490186272388025000000)
def q11EdgeS004G021082F04AtanArgument : Rat := ((9487172641053044374789 : Rat) / 1134563147525000000000)
theorem q11EdgeS004G021082F04U_exact : q11EdgeS004G021082X + frequencyEdge 4 = q11EdgeS004G021082F04U := by
  have hBridge1 : q11EdgeS004G021082X = N3.frac (2978505142607437752289) (1446370555210134805000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1446370555210134805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1446370555210134805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((2978505142607437752289 : Int) * 2 + (9 : Int) * 1446370555210134805000) * (1446370555210134805000 : Int) = (9487172641053044374789 : Int) * 1446370555210134805000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G021082X + frequencyEdge 4) = N3.frac (9487172641053044374789) (1446370555210134805000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G021082F04U = N3.frac (9487172641053044374789) (1446370555210134805000) := rfl
  have hInt9 : (1446370555210134805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1446370555210134805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (9487172641053044374789 : Int) * 1446370555210134805000 = (9487172641053044374789 : Int) * 1446370555210134805000 := rfl
  have hBridge12 : (q11EdgeS004G021082X + frequencyEdge 4) = q11EdgeS004G021082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G021082F04LogArgument_exact : q11EdgeS004G021082F04U ^ 2 + q11EdgeS004G021082Y ^ 2 = q11EdgeS004G021082F04LogArgument := by
  have hBridge1 : q11EdgeS004G021082F04U = N3.frac (9487172641053044374789) (1446370555210134805000) := rfl
  have hInt2 : (1446370555210134805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1446370555210134805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2091987782978873614109490186272388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9487172641053044374789 : Int) * (9487172641053044374789 : Int) * (2091987782978873614109490186272388025000000 : Int) = (90006444721145397163517115601194755898794521 : Int) * 1446370555210134805000 * 1446370555210134805000 := rfl
  have hBridge6 : (q11EdgeS004G021082F04U * q11EdgeS004G021082F04U) = N3.frac (90006444721145397163517115601194755898794521) (2091987782978873614109490186272388025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082F04U ^ 2) = (q11EdgeS004G021082F04U * q11EdgeS004G021082F04U) := pow_two q11EdgeS004G021082F04U
  have hBridge8 : (q11EdgeS004G021082F04U ^ 2) = N3.frac (90006444721145397163517115601194755898794521) (2091987782978873614109490186272388025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((90006444721145397163517115601194755898794521 : Int) * 83679511319154944564379607450895521 + (51489341428873396545025000000000000 : Int) * 2091987782978873614109490186272388025000000) * (2091987782978873614109490186272388025000000 : Int) = (91293678256867232077142740601194755898794521 : Int) * 2091987782978873614109490186272388025000000 * 83679511319154944564379607450895521 := rfl
  have hBridge21 : ((q11EdgeS004G021082F04U ^ 2) + (q11EdgeS004G021082Y ^ 2)) = N3.frac (91293678256867232077142740601194755898794521) (2091987782978873614109490186272388025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G021082F04LogArgument = N3.frac (91293678256867232077142740601194755898794521) (2091987782978873614109490186272388025000000) := rfl
  have hInt23 : (2091987782978873614109490186272388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2091987782978873614109490186272388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (91293678256867232077142740601194755898794521 : Int) * 2091987782978873614109490186272388025000000 = (91293678256867232077142740601194755898794521 : Int) * 2091987782978873614109490186272388025000000 := rfl
  have hBridge26 : ((q11EdgeS004G021082F04U ^ 2) + (q11EdgeS004G021082Y ^ 2)) = q11EdgeS004G021082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G021082F04AtanArgument_exact : q11EdgeS004G021082F04U / q11EdgeS004G021082Y = q11EdgeS004G021082F04AtanArgument := by
  have hBridge1 : q11EdgeS004G021082F04U = N3.frac (9487172641053044374789) (1446370555210134805000) := rfl
  have hBridge2 : q11EdgeS004G021082Y = N3.frac (226912629505000000) (289274111042026961) := rfl
  have hInt3 : (1446370555210134805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (289274111042026961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1134563147525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (226912629505000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9487172641053044374789 : Int) * 289274111042026961 * (1134563147525000000000 : Int) = (9487172641053044374789 : Int) * 1446370555210134805000 * (226912629505000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G021082F04U / q11EdgeS004G021082Y) = N3.frac (9487172641053044374789) (1134563147525000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G021082F04AtanArgument = N3.frac (9487172641053044374789) (1134563147525000000000) := rfl
  have hInt10 : (1134563147525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1134563147525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (9487172641053044374789 : Int) * 1134563147525000000000 = (9487172641053044374789 : Int) * 1134563147525000000000 := rfl
  have hBridge13 : (q11EdgeS004G021082F04U / q11EdgeS004G021082Y) = q11EdgeS004G021082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G021082F04LogK : Int := 6
def q11EdgeS004G021082F04LogDown : Rat := ((46857750035 : Rat) / 68719476736)
def q11EdgeS004G021082F04LogUp : Rat := ((749724000561 : Rat) / 1099511627776)
def q11EdgeS004G021082F04LogY : Rat := ((-21861726701 : Rat) / 115577226771)
theorem q11EdgeS004G021082F04LogK_exact : logRed q11EdgeS004G021082F04LogArgument = q11EdgeS004G021082F04LogK := by
  have hBridge1 : q11EdgeS004G021082F04LogArgument = N3.frac (91293678256867232077142740601194755898794521) (2091987782978873614109490186272388025000000) := rfl
  have hInt2 : (2091987782978873614109490186272388025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (924196428600902127651615817986431494787881 : Int) * 91293678256867232077142740601194755898794521 + (-40331636774041614746714894063983825602309700 : Int) * 2091987782978873614109490186272388025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G021082F04LogArgument.num = (91293678256867232077142740601194755898794521 : Int) ∧ q11EdgeS004G021082F04LogArgument.den = (2091987782978873614109490186272388025000000 : Nat) := N3.canonical hInt2 (924196428600902127651615817986431494787881) (-40331636774041614746714894063983825602309700) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 91293678256867232077142740601194755898794521 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (91293678256867232077142740601194755898794521 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 91293678256867232077142740601194755898794521 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 2091987782978873614109490186272388025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (2091987782978873614109490186272388025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 2091987782978873614109490186272388025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt12 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt13 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge14 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (6 : Int) = (64 : Rat) := hBridge14
  have hBridge16 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge15.trans hBridge11
  have hInt17 : (2091987782978873614109490186272388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (133887218110647911303007371921432833600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (91293678256867232077142740601194755898794521 : Int) * 1 * (133887218110647911303007371921432833600000000 : Int) = (91293678256867232077142740601194755898794521 : Int) * 2091987782978873614109490186272388025000000 * (64 : Int) := rfl
  have hBridge22 : (q11EdgeS004G021082F04LogArgument / pow2z (6 : Int)) = N3.frac (91293678256867232077142740601194755898794521) (133887218110647911303007371921432833600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (133887218110647911303007371921432833600000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 133887218110647911303007371921432833599999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (91293678256867232077142740601194755898794521 : Int) * 3 ≤ (4 : Int) * 133887218110647911303007371921432833600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 261667837671989948980601265882147066703616437 rfl
  have hBridge42 : (q11EdgeS004G021082F04LogArgument / pow2z (6 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (133887218110647911303007371921432833600000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 133887218110647911303007371921432833599999999 rfl
  have hInt45 : (2 : Int) * 133887218110647911303007371921432833600000000 ≤ (91293678256867232077142740601194755898794521 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6106598549305873625413477960718600496383563 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G021082F04LogArgument / pow2z (6 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 140 = 6 := rfl
  have he : (Nat.log2 q11EdgeS004G021082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G021082F04LogArgument.den : Int) = 6 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 91293678256867232077142740601194755898794521 : Int) - (Nat.log2 2091987782978873614109490186272388025000000 : Int)) = 6
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G021082F04LogArgument (6) he hBridge42 hBridge46
theorem q11EdgeS004G021082F04LogDown_exact : rdn (q11EdgeS004G021082F04LogArgument / pow2z q11EdgeS004G021082F04LogK) = q11EdgeS004G021082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G021082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS004G021082F04LogK]
  have hBridge8 : pow2z q11EdgeS004G021082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082F04LogArgument = N3.frac (91293678256867232077142740601194755898794521) (2091987782978873614109490186272388025000000) := rfl
  have hInt10 : (2091987782978873614109490186272388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (133887218110647911303007371921432833600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (91293678256867232077142740601194755898794521 : Int) * 1 * (133887218110647911303007371921432833600000000 : Int) = (91293678256867232077142740601194755898794521 : Int) * 2091987782978873614109490186272388025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS004G021082F04LogArgument / pow2z q11EdgeS004G021082F04LogK) = N3.frac (91293678256867232077142740601194755898794521) (133887218110647911303007371921432833600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (133887218110647911303007371921432833600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (749724000560 : Int) * 133887218110647911303007371921432833600000000 ≤ (91293678256867232077142740601194755898794521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 102271795756047085412932894749754884860215296 rfl
  have hInt18 : (91293678256867232077142740601194755898794521 : Int) * 1099511627776 < ((749724000560 : Int)+1) * 133887218110647911303007371921432833600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31615422354600825890074477171677948739784703 rfl
  have hBridge19 : (rdn (q11EdgeS004G021082F04LogArgument / pow2z q11EdgeS004G021082F04LogK)) = N3.frac (749724000560) 1099511627776 := root129_rdn_cert (749724000560 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G021082F04LogDown = N3.frac (46857750035) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (749724000560 : Int) * 68719476736 = (46857750035 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G021082F04LogArgument / pow2z q11EdgeS004G021082F04LogK)) = q11EdgeS004G021082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G021082F04LogUp_exact : rup (q11EdgeS004G021082F04LogArgument / pow2z q11EdgeS004G021082F04LogK) = q11EdgeS004G021082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G021082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS004G021082F04LogK]
  have hBridge8 : pow2z q11EdgeS004G021082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082F04LogArgument = N3.frac (91293678256867232077142740601194755898794521) (2091987782978873614109490186272388025000000) := rfl
  have hInt10 : (2091987782978873614109490186272388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (133887218110647911303007371921432833600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (91293678256867232077142740601194755898794521 : Int) * 1 * (133887218110647911303007371921432833600000000 : Int) = (91293678256867232077142740601194755898794521 : Int) * 2091987782978873614109490186272388025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS004G021082F04LogArgument / pow2z q11EdgeS004G021082F04LogK) = N3.frac (91293678256867232077142740601194755898794521) (133887218110647911303007371921432833600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (133887218110647911303007371921432833600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((749724000561 : Int)-1) * 133887218110647911303007371921432833600000000 < (91293678256867232077142740601194755898794521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 102271795756047085412932894749754884860215295 rfl
  have hInt18 : (91293678256867232077142740601194755898794521 : Int) * 1099511627776 ≤ (749724000561 : Int) * 133887218110647911303007371921432833600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31615422354600825890074477171677948739784704 rfl
  have hBridge19 : (rup (q11EdgeS004G021082F04LogArgument / pow2z q11EdgeS004G021082F04LogK)) = N3.frac (749724000561) 1099511627776 := root129_rup_cert (749724000561 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G021082F04LogUp = N3.frac (749724000561) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (749724000561 : Int) * 1099511627776 = (749724000561 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G021082F04LogArgument / pow2z q11EdgeS004G021082F04LogK)) = q11EdgeS004G021082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G021082F04LogY_exact : logCoordinate q11EdgeS004G021082F04LogDown = q11EdgeS004G021082F04LogY := by
  have hBridge1 : q11EdgeS004G021082F04LogDown = N3.frac (46857750035) (68719476736) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((46857750035 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-21861726701 : Int) * 68719476736 * 1 := rfl
  have hBridge7 : (q11EdgeS004G021082F04LogDown - (1 : Rat)) = N3.frac (-21861726701) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((46857750035 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (115577226771 : Int) * 68719476736 * 1 := rfl
  have hBridge13 : (q11EdgeS004G021082F04LogDown + (1 : Rat)) = N3.frac (115577226771) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (115577226771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (115577226771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-21861726701 : Int) * 68719476736 * (115577226771 : Int) = (-21861726701 : Int) * 68719476736 * (115577226771 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G021082F04LogDown - (1 : Rat)) / (q11EdgeS004G021082F04LogDown + (1 : Rat))) = N3.frac (-21861726701) (115577226771) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G021082F04LogDown = ((q11EdgeS004G021082F04LogDown - (1 : Rat)) / (q11EdgeS004G021082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G021082F04LogDown = N3.frac (-21861726701) (115577226771) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G021082F04LogY = N3.frac (-21861726701) (115577226771) := rfl
  have hInt23 : (115577226771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (115577226771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-21861726701 : Int) * 115577226771 = (-21861726701 : Int) * 115577226771 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G021082F04LogDown = q11EdgeS004G021082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G021082F04LogH0 : Rat := ((55248917800654970219299683871953594462324222950461841431655790933895099123118246009611185041740946285389358958884 : Rat) / 54583599302222483164463921364063725584785414626238343696177399020574277412157502637607129088592506742613688385795)
def q11EdgeS004G021082F04LogH1 : Rat := ((1392068727111204569110597964100502027078672607914193890917281226408864830741755074468650489 : Rat) / 4086181291563226646281138956019001978664574655593732695064240370981973640278800214828697995)
def q11EdgeS004G021082F04LogH2 : Rat := ((62787388800125730088658238985796930052366209715492519767241765096224 : Rat) / 305895502696200384970637513278718390276696067701494753651909547562195)
def q11EdgeS004G021082F04LogH3 : Rat := ((673015344510572101330983237647075960331682957 : Rat) / 4579926924092191610140780856257739906557859679)
def q11EdgeS004G021082F04LogH4 : Rat := ((5601498691776655445980 : Rat) / 48979682942942249983617)
def q11EdgeS004G021082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G021082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G021082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G021082F04LogP1 : Rat := ((477935094349216343401 : Rat) / 13358095348075159086441)
def q11EdgeS004G021082F04LogP2 : Rat := ((228421954410594327941338483886365156246801 : Rat) / 178438711328267205589900552841210645710046481)
def q11EdgeS004G021082F04LogP3 : Rat := ((109170868332659794392288110160912685641577122599857878323710201 : Rat) / 2383601319710652350420552051522480963195034293777881197287606864121)
def q11EdgeS004G021082F04LogP4 : Rat := ((52176589256755633547942369867041498321982214194598757912340444094181949792822733601 : Rat) / 31840373700492675165827056800148067366217464848782332688812262631028366028146495180483361)
def q11EdgeS004G021082F04LogP5 : Rat := ((24937023109247811566145492733206804634863930397350597834313010390678541407750699873957018036326357317001 : Rat) / 425326747809525842839978608031665394167159075009649431398784927433046317497331189383951655235785766825561208201)
def q11EdgeS004G021082F04LogP6 : Rat := ((11918278492506941115677789789812315110851225814985776061448333800392024549009501758476301937333194426266156622415250231460401 : Rat) / 5681555251326363521130782912592538271648556770487778970801001916519501371132939003741810237311763458951173355444437373963515357102641)
theorem q11EdgeS004G021082F04LogH6_exact : hsum (q11EdgeS004G021082F04LogY ^ 2) 6 0 = q11EdgeS004G021082F04LogH6 := by
  have hBridge1 : q11EdgeS004G021082F04LogY = N3.frac (-21861726701) (115577226771) := rfl
  have hInt2 : (115577226771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (115577226771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13358095348075159086441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-21861726701 : Int) * (-21861726701 : Int) * (13358095348075159086441 : Int) = (477935094349216343401 : Int) * 115577226771 * 115577226771 := rfl
  have hBridge6 : (q11EdgeS004G021082F04LogY * q11EdgeS004G021082F04LogY) = N3.frac (477935094349216343401) (13358095348075159086441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082F04LogY ^ 2) = (q11EdgeS004G021082F04LogY * q11EdgeS004G021082F04LogY) := pow_two q11EdgeS004G021082F04LogY
  have hBridge8 : (q11EdgeS004G021082F04LogY ^ 2) = N3.frac (477935094349216343401) (13358095348075159086441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G021082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G021082F04LogH5_exact : hsum (q11EdgeS004G021082F04LogY ^ 2) 5 1 = q11EdgeS004G021082F04LogH5 := by
  have hBridge1 : q11EdgeS004G021082F04LogY = N3.frac (-21861726701) (115577226771) := rfl
  have hInt2 : (115577226771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (115577226771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13358095348075159086441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-21861726701 : Int) * (-21861726701 : Int) * (13358095348075159086441 : Int) = (477935094349216343401 : Int) * 115577226771 * 115577226771 := rfl
  have hBridge6 : (q11EdgeS004G021082F04LogY * q11EdgeS004G021082F04LogY) = N3.frac (477935094349216343401) (13358095348075159086441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082F04LogY ^ 2) = (q11EdgeS004G021082F04LogY * q11EdgeS004G021082F04LogY) := pow_two q11EdgeS004G021082F04LogY
  have hBridge8 : (q11EdgeS004G021082F04LogY ^ 2) = N3.frac (477935094349216343401) (13358095348075159086441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G021082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (13358095348075159086441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (477935094349216343401 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 13358095348075159086441 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G021082F04LogY ^ 2) * q11EdgeS004G021082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G021082F04LogY ^ 2) * q11EdgeS004G021082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G021082F04LogY ^ 2) * q11EdgeS004G021082F04LogH6)) = q11EdgeS004G021082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G021082F04LogY ^ 2) 5 0 q11EdgeS004G021082F04LogH6 q11EdgeS004G021082F04LogH5 q11EdgeS004G021082F04LogH6_exact hBridge32
theorem q11EdgeS004G021082F04LogH4_exact : hsum (q11EdgeS004G021082F04LogY ^ 2) 4 2 = q11EdgeS004G021082F04LogH4 := by
  have hBridge1 : q11EdgeS004G021082F04LogY = N3.frac (-21861726701) (115577226771) := rfl
  have hInt2 : (115577226771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (115577226771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13358095348075159086441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-21861726701 : Int) * (-21861726701 : Int) * (13358095348075159086441 : Int) = (477935094349216343401 : Int) * 115577226771 * 115577226771 := rfl
  have hBridge6 : (q11EdgeS004G021082F04LogY * q11EdgeS004G021082F04LogY) = N3.frac (477935094349216343401) (13358095348075159086441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082F04LogY ^ 2) = (q11EdgeS004G021082F04LogY * q11EdgeS004G021082F04LogY) := pow_two q11EdgeS004G021082F04LogY
  have hBridge8 : (q11EdgeS004G021082F04LogY ^ 2) = N3.frac (477935094349216343401) (13358095348075159086441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082F04LogH4 = N3.frac (5601498691776655445980) (48979682942942249983617) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G021082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (13358095348075159086441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (146939048828826749950851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (477935094349216343401 : Int) * (1 : Int) * (146939048828826749950851 : Int) = (477935094349216343401 : Int) * 13358095348075159086441 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G021082F04LogY ^ 2) * q11EdgeS004G021082F04LogH5) = N3.frac (477935094349216343401) (146939048828826749950851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (146939048828826749950851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (48979682942942249983617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 146939048828826749950851 + (477935094349216343401 : Int) * 9) * (48979682942942249983617 : Int) = (5601498691776655445980 : Int) * 9 * 146939048828826749950851 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G021082F04LogY ^ 2) * q11EdgeS004G021082F04LogH5)) = N3.frac (5601498691776655445980) (48979682942942249983617) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (48979682942942249983617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (48979682942942249983617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5601498691776655445980 : Int) * 48979682942942249983617 = (5601498691776655445980 : Int) * 48979682942942249983617 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G021082F04LogY ^ 2) * q11EdgeS004G021082F04LogH5)) = q11EdgeS004G021082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G021082F04LogY ^ 2) 4 1 q11EdgeS004G021082F04LogH5 q11EdgeS004G021082F04LogH4 q11EdgeS004G021082F04LogH5_exact hBridge32
theorem q11EdgeS004G021082F04LogH3_exact : hsum (q11EdgeS004G021082F04LogY ^ 2) 3 3 = q11EdgeS004G021082F04LogH3 := by
  have hBridge1 : q11EdgeS004G021082F04LogY = N3.frac (-21861726701) (115577226771) := rfl
  have hInt2 : (115577226771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (115577226771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13358095348075159086441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-21861726701 : Int) * (-21861726701 : Int) * (13358095348075159086441 : Int) = (477935094349216343401 : Int) * 115577226771 * 115577226771 := rfl
  have hBridge6 : (q11EdgeS004G021082F04LogY * q11EdgeS004G021082F04LogY) = N3.frac (477935094349216343401) (13358095348075159086441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082F04LogY ^ 2) = (q11EdgeS004G021082F04LogY * q11EdgeS004G021082F04LogY) := pow_two q11EdgeS004G021082F04LogY
  have hBridge8 : (q11EdgeS004G021082F04LogY ^ 2) = N3.frac (477935094349216343401) (13358095348075159086441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082F04LogH3 = N3.frac (673015344510572101330983237647075960331682957) (4579926924092191610140780856257739906557859679) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G021082F04LogH4 = N3.frac (5601498691776655445980) (48979682942942249983617) := rfl
  have hInt19 : (13358095348075159086441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (48979682942942249983617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (654275274870313087162968693751105700936837097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (477935094349216343401 : Int) * (5601498691776655445980 : Int) * (654275274870313087162968693751105700936837097 : Int) = (2677152805751287738287791985138608484977980 : Int) * 13358095348075159086441 * 48979682942942249983617 := rfl
  have hBridge23 : ((q11EdgeS004G021082F04LogY ^ 2) * q11EdgeS004G021082F04LogH4) = N3.frac (2677152805751287738287791985138608484977980) (654275274870313087162968693751105700936837097) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (654275274870313087162968693751105700936837097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4579926924092191610140780856257739906557859679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 654275274870313087162968693751105700936837097 + (2677152805751287738287791985138608484977980 : Int) * 7) * (4579926924092191610140780856257739906557859679 : Int) = (673015344510572101330983237647075960331682957 : Int) * 7 * 654275274870313087162968693751105700936837097 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G021082F04LogY ^ 2) * q11EdgeS004G021082F04LogH4)) = N3.frac (673015344510572101330983237647075960331682957) (4579926924092191610140780856257739906557859679) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4579926924092191610140780856257739906557859679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4579926924092191610140780856257739906557859679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (673015344510572101330983237647075960331682957 : Int) * 4579926924092191610140780856257739906557859679 = (673015344510572101330983237647075960331682957 : Int) * 4579926924092191610140780856257739906557859679 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G021082F04LogY ^ 2) * q11EdgeS004G021082F04LogH4)) = q11EdgeS004G021082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G021082F04LogY ^ 2) 3 2 q11EdgeS004G021082F04LogH4 q11EdgeS004G021082F04LogH3 q11EdgeS004G021082F04LogH4_exact hBridge32
theorem q11EdgeS004G021082F04LogH2_exact : hsum (q11EdgeS004G021082F04LogY ^ 2) 2 4 = q11EdgeS004G021082F04LogH2 := by
  have hBridge1 : q11EdgeS004G021082F04LogY = N3.frac (-21861726701) (115577226771) := rfl
  have hInt2 : (115577226771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (115577226771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13358095348075159086441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-21861726701 : Int) * (-21861726701 : Int) * (13358095348075159086441 : Int) = (477935094349216343401 : Int) * 115577226771 * 115577226771 := rfl
  have hBridge6 : (q11EdgeS004G021082F04LogY * q11EdgeS004G021082F04LogY) = N3.frac (477935094349216343401) (13358095348075159086441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082F04LogY ^ 2) = (q11EdgeS004G021082F04LogY * q11EdgeS004G021082F04LogY) := pow_two q11EdgeS004G021082F04LogY
  have hBridge8 : (q11EdgeS004G021082F04LogY ^ 2) = N3.frac (477935094349216343401) (13358095348075159086441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082F04LogH2 = N3.frac (62787388800125730088658238985796930052366209715492519767241765096224) (305895502696200384970637513278718390276696067701494753651909547562195) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G021082F04LogH3 = N3.frac (673015344510572101330983237647075960331682957) (4579926924092191610140780856257739906557859679) := rfl
  have hInt19 : (13358095348075159086441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4579926924092191610140780856257739906557859679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (61179100539240076994127502655743678055339213540298950730381909512439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (477935094349216343401 : Int) * (673015344510572101330983237647075960331682957 : Int) * (61179100539240076994127502655743678055339213540298950730381909512439 : Int) = (321657652177130618906147266010650399405399235038713807371971116757 : Int) * 13358095348075159086441 * 4579926924092191610140780856257739906557859679 := rfl
  have hBridge23 : ((q11EdgeS004G021082F04LogY ^ 2) * q11EdgeS004G021082F04LogH3) = N3.frac (321657652177130618906147266010650399405399235038713807371971116757) (61179100539240076994127502655743678055339213540298950730381909512439) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (61179100539240076994127502655743678055339213540298950730381909512439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (305895502696200384970637513278718390276696067701494753651909547562195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 61179100539240076994127502655743678055339213540298950730381909512439 + (321657652177130618906147266010650399405399235038713807371971116757 : Int) * 5) * (305895502696200384970637513278718390276696067701494753651909547562195 : Int) = (62787388800125730088658238985796930052366209715492519767241765096224 : Int) * 5 * 61179100539240076994127502655743678055339213540298950730381909512439 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G021082F04LogY ^ 2) * q11EdgeS004G021082F04LogH3)) = N3.frac (62787388800125730088658238985796930052366209715492519767241765096224) (305895502696200384970637513278718390276696067701494753651909547562195) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (305895502696200384970637513278718390276696067701494753651909547562195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (305895502696200384970637513278718390276696067701494753651909547562195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (62787388800125730088658238985796930052366209715492519767241765096224 : Int) * 305895502696200384970637513278718390276696067701494753651909547562195 = (62787388800125730088658238985796930052366209715492519767241765096224 : Int) * 305895502696200384970637513278718390276696067701494753651909547562195 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G021082F04LogY ^ 2) * q11EdgeS004G021082F04LogH3)) = q11EdgeS004G021082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G021082F04LogY ^ 2) 2 3 q11EdgeS004G021082F04LogH3 q11EdgeS004G021082F04LogH2 q11EdgeS004G021082F04LogH3_exact hBridge32
theorem q11EdgeS004G021082F04LogH1_exact : hsum (q11EdgeS004G021082F04LogY ^ 2) 1 5 = q11EdgeS004G021082F04LogH1 := by
  have hBridge1 : q11EdgeS004G021082F04LogY = N3.frac (-21861726701) (115577226771) := rfl
  have hInt2 : (115577226771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (115577226771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13358095348075159086441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-21861726701 : Int) * (-21861726701 : Int) * (13358095348075159086441 : Int) = (477935094349216343401 : Int) * 115577226771 * 115577226771 := rfl
  have hBridge6 : (q11EdgeS004G021082F04LogY * q11EdgeS004G021082F04LogY) = N3.frac (477935094349216343401) (13358095348075159086441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082F04LogY ^ 2) = (q11EdgeS004G021082F04LogY * q11EdgeS004G021082F04LogY) := pow_two q11EdgeS004G021082F04LogY
  have hBridge8 : (q11EdgeS004G021082F04LogY ^ 2) = N3.frac (477935094349216343401) (13358095348075159086441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082F04LogH1 = N3.frac (1392068727111204569110597964100502027078672607914193890917281226408864830741755074468650489) (4086181291563226646281138956019001978664574655593732695064240370981973640278800214828697995) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G021082F04LogH2 = N3.frac (62787388800125730088658238985796930052366209715492519767241765096224) (305895502696200384970637513278718390276696067701494753651909547562195) := rfl
  have hInt19 : (13358095348075159086441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (305895502696200384970637513278718390276696067701494753651909547562195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4086181291563226646281138956019001978664574655593732695064240370981973640278800214828697995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (477935094349216343401 : Int) * (62787388800125730088658238985796930052366209715492519767241765096224 : Int) * (4086181291563226646281138956019001978664574655593732695064240370981973640278800214828697995 : Int) = (30008296590129020350218312094168034190481056049616325895867769414873617315488336192417824 : Int) * 13358095348075159086441 * 305895502696200384970637513278718390276696067701494753651909547562195 := rfl
  have hBridge23 : ((q11EdgeS004G021082F04LogY ^ 2) * q11EdgeS004G021082F04LogH2) = N3.frac (30008296590129020350218312094168034190481056049616325895867769414873617315488336192417824) (4086181291563226646281138956019001978664574655593732695064240370981973640278800214828697995) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4086181291563226646281138956019001978664574655593732695064240370981973640278800214828697995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4086181291563226646281138956019001978664574655593732695064240370981973640278800214828697995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4086181291563226646281138956019001978664574655593732695064240370981973640278800214828697995 + (30008296590129020350218312094168034190481056049616325895867769414873617315488336192417824 : Int) * 3) * (4086181291563226646281138956019001978664574655593732695064240370981973640278800214828697995 : Int) = (1392068727111204569110597964100502027078672607914193890917281226408864830741755074468650489 : Int) * 3 * 4086181291563226646281138956019001978664574655593732695064240370981973640278800214828697995 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G021082F04LogY ^ 2) * q11EdgeS004G021082F04LogH2)) = N3.frac (1392068727111204569110597964100502027078672607914193890917281226408864830741755074468650489) (4086181291563226646281138956019001978664574655593732695064240370981973640278800214828697995) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4086181291563226646281138956019001978664574655593732695064240370981973640278800214828697995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4086181291563226646281138956019001978664574655593732695064240370981973640278800214828697995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1392068727111204569110597964100502027078672607914193890917281226408864830741755074468650489 : Int) * 4086181291563226646281138956019001978664574655593732695064240370981973640278800214828697995 = (1392068727111204569110597964100502027078672607914193890917281226408864830741755074468650489 : Int) * 4086181291563226646281138956019001978664574655593732695064240370981973640278800214828697995 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G021082F04LogY ^ 2) * q11EdgeS004G021082F04LogH2)) = q11EdgeS004G021082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G021082F04LogY ^ 2) 1 4 q11EdgeS004G021082F04LogH2 q11EdgeS004G021082F04LogH1 q11EdgeS004G021082F04LogH2_exact hBridge32
theorem q11EdgeS004G021082F04LogH0_exact : hsum (q11EdgeS004G021082F04LogY ^ 2) 0 6 = q11EdgeS004G021082F04LogH0 := by
  have hBridge1 : q11EdgeS004G021082F04LogY = N3.frac (-21861726701) (115577226771) := rfl
  have hInt2 : (115577226771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (115577226771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13358095348075159086441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-21861726701 : Int) * (-21861726701 : Int) * (13358095348075159086441 : Int) = (477935094349216343401 : Int) * 115577226771 * 115577226771 := rfl
  have hBridge6 : (q11EdgeS004G021082F04LogY * q11EdgeS004G021082F04LogY) = N3.frac (477935094349216343401) (13358095348075159086441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082F04LogY ^ 2) = (q11EdgeS004G021082F04LogY * q11EdgeS004G021082F04LogY) := pow_two q11EdgeS004G021082F04LogY
  have hBridge8 : (q11EdgeS004G021082F04LogY ^ 2) = N3.frac (477935094349216343401) (13358095348075159086441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082F04LogH0 = N3.frac (55248917800654970219299683871953594462324222950461841431655790933895099123118246009611185041740946285389358958884) (54583599302222483164463921364063725584785414626238343696177399020574277412157502637607129088592506742613688385795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G021082F04LogH1 = N3.frac (1392068727111204569110597964100502027078672607914193890917281226408864830741755074468650489) (4086181291563226646281138956019001978664574655593732695064240370981973640278800214828697995) := rfl
  have hInt19 : (13358095348075159086441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4086181291563226646281138956019001978664574655593732695064240370981973640278800214828697995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54583599302222483164463921364063725584785414626238343696177399020574277412157502637607129088592506742613688385795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (477935094349216343401 : Int) * (1392068727111204569110597964100502027078672607914193890917281226408864830741755074468650489 : Int) * (54583599302222483164463921364063725584785414626238343696177399020574277412157502637607129088592506742613688385795 : Int) = (665318498432487054835762507889868877538808324223497735478391913320821710960743372004055953148439542775670573089 : Int) * 13358095348075159086441 * 4086181291563226646281138956019001978664574655593732695064240370981973640278800214828697995 := rfl
  have hBridge23 : ((q11EdgeS004G021082F04LogY ^ 2) * q11EdgeS004G021082F04LogH1) = N3.frac (665318498432487054835762507889868877538808324223497735478391913320821710960743372004055953148439542775670573089) (54583599302222483164463921364063725584785414626238343696177399020574277412157502637607129088592506742613688385795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54583599302222483164463921364063725584785414626238343696177399020574277412157502637607129088592506742613688385795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (54583599302222483164463921364063725584785414626238343696177399020574277412157502637607129088592506742613688385795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 54583599302222483164463921364063725584785414626238343696177399020574277412157502637607129088592506742613688385795 + (665318498432487054835762507889868877538808324223497735478391913320821710960743372004055953148439542775670573089 : Int) * 1) * (54583599302222483164463921364063725584785414626238343696177399020574277412157502637607129088592506742613688385795 : Int) = (55248917800654970219299683871953594462324222950461841431655790933895099123118246009611185041740946285389358958884 : Int) * 1 * 54583599302222483164463921364063725584785414626238343696177399020574277412157502637607129088592506742613688385795 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G021082F04LogY ^ 2) * q11EdgeS004G021082F04LogH1)) = N3.frac (55248917800654970219299683871953594462324222950461841431655790933895099123118246009611185041740946285389358958884) (54583599302222483164463921364063725584785414626238343696177399020574277412157502637607129088592506742613688385795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (54583599302222483164463921364063725584785414626238343696177399020574277412157502637607129088592506742613688385795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (54583599302222483164463921364063725584785414626238343696177399020574277412157502637607129088592506742613688385795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (55248917800654970219299683871953594462324222950461841431655790933895099123118246009611185041740946285389358958884 : Int) * 54583599302222483164463921364063725584785414626238343696177399020574277412157502637607129088592506742613688385795 = (55248917800654970219299683871953594462324222950461841431655790933895099123118246009611185041740946285389358958884 : Int) * 54583599302222483164463921364063725584785414626238343696177399020574277412157502637607129088592506742613688385795 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G021082F04LogY ^ 2) * q11EdgeS004G021082F04LogH1)) = q11EdgeS004G021082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G021082F04LogY ^ 2) 0 5 q11EdgeS004G021082F04LogH1 q11EdgeS004G021082F04LogH0 q11EdgeS004G021082F04LogH1_exact hBridge32
theorem q11EdgeS004G021082F04LogP0_exact : (q11EdgeS004G021082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G021082F04LogP0 := by
  have hBridge1 : q11EdgeS004G021082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G021082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G021082F04LogP1_exact : (q11EdgeS004G021082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G021082F04LogP1 := by
  have hBridge1 : q11EdgeS004G021082F04LogP1 = N3.frac (477935094349216343401) (13358095348075159086441) := rfl
  have hBridge2 : q11EdgeS004G021082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G021082F04LogY = N3.frac (-21861726701) (115577226771) := rfl
  have hInt4 : (115577226771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (115577226771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13358095348075159086441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-21861726701 : Int) * (-21861726701 : Int) * (13358095348075159086441 : Int) = (477935094349216343401 : Int) * 115577226771 * 115577226771 := rfl
  have hBridge8 : (q11EdgeS004G021082F04LogY * q11EdgeS004G021082F04LogY) = N3.frac (477935094349216343401) (13358095348075159086441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082F04LogY ^ 2) = (q11EdgeS004G021082F04LogY * q11EdgeS004G021082F04LogY) := pow_two q11EdgeS004G021082F04LogY
  have hBridge10 : (q11EdgeS004G021082F04LogY ^ 2) = N3.frac (477935094349216343401) (13358095348075159086441) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13358095348075159086441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13358095348075159086441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (477935094349216343401 : Int) * (13358095348075159086441 : Int) = (477935094349216343401 : Int) * 1 * 13358095348075159086441 := rfl
  have hBridge15 : (q11EdgeS004G021082F04LogP0 * (q11EdgeS004G021082F04LogY ^ 2)) = N3.frac (477935094349216343401) (13358095348075159086441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13358095348075159086441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13358095348075159086441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (477935094349216343401 : Int) * 13358095348075159086441 = (477935094349216343401 : Int) * 13358095348075159086441 := rfl
  have hBridge19 : (q11EdgeS004G021082F04LogP0 * (q11EdgeS004G021082F04LogY ^ 2)) = q11EdgeS004G021082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082F04LogY ^ 2) 0 q11EdgeS004G021082F04LogP0 q11EdgeS004G021082F04LogP1 q11EdgeS004G021082F04LogP0_exact hBridge19
theorem q11EdgeS004G021082F04LogP2_exact : (q11EdgeS004G021082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G021082F04LogP2 := by
  have hBridge1 : q11EdgeS004G021082F04LogP2 = N3.frac (228421954410594327941338483886365156246801) (178438711328267205589900552841210645710046481) := rfl
  have hBridge2 : q11EdgeS004G021082F04LogP1 = N3.frac (477935094349216343401) (13358095348075159086441) := rfl
  have hBridge3 : q11EdgeS004G021082F04LogY = N3.frac (-21861726701) (115577226771) := rfl
  have hInt4 : (115577226771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (115577226771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13358095348075159086441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-21861726701 : Int) * (-21861726701 : Int) * (13358095348075159086441 : Int) = (477935094349216343401 : Int) * 115577226771 * 115577226771 := rfl
  have hBridge8 : (q11EdgeS004G021082F04LogY * q11EdgeS004G021082F04LogY) = N3.frac (477935094349216343401) (13358095348075159086441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082F04LogY ^ 2) = (q11EdgeS004G021082F04LogY * q11EdgeS004G021082F04LogY) := pow_two q11EdgeS004G021082F04LogY
  have hBridge10 : (q11EdgeS004G021082F04LogY ^ 2) = N3.frac (477935094349216343401) (13358095348075159086441) := hBridge9.trans hBridge8
  have hInt11 : (13358095348075159086441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13358095348075159086441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (178438711328267205589900552841210645710046481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (477935094349216343401 : Int) * (477935094349216343401 : Int) * (178438711328267205589900552841210645710046481 : Int) = (228421954410594327941338483886365156246801 : Int) * 13358095348075159086441 * 13358095348075159086441 := rfl
  have hBridge15 : (q11EdgeS004G021082F04LogP1 * (q11EdgeS004G021082F04LogY ^ 2)) = N3.frac (228421954410594327941338483886365156246801) (178438711328267205589900552841210645710046481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (178438711328267205589900552841210645710046481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (178438711328267205589900552841210645710046481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (228421954410594327941338483886365156246801 : Int) * 178438711328267205589900552841210645710046481 = (228421954410594327941338483886365156246801 : Int) * 178438711328267205589900552841210645710046481 := rfl
  have hBridge19 : (q11EdgeS004G021082F04LogP1 * (q11EdgeS004G021082F04LogY ^ 2)) = q11EdgeS004G021082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082F04LogY ^ 2) 1 q11EdgeS004G021082F04LogP1 q11EdgeS004G021082F04LogP2 q11EdgeS004G021082F04LogP1_exact hBridge19
theorem q11EdgeS004G021082F04LogP3_exact : (q11EdgeS004G021082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G021082F04LogP3 := by
  have hBridge1 : q11EdgeS004G021082F04LogP3 = N3.frac (109170868332659794392288110160912685641577122599857878323710201) (2383601319710652350420552051522480963195034293777881197287606864121) := rfl
  have hBridge2 : q11EdgeS004G021082F04LogP2 = N3.frac (228421954410594327941338483886365156246801) (178438711328267205589900552841210645710046481) := rfl
  have hBridge3 : q11EdgeS004G021082F04LogY = N3.frac (-21861726701) (115577226771) := rfl
  have hInt4 : (115577226771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (115577226771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13358095348075159086441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-21861726701 : Int) * (-21861726701 : Int) * (13358095348075159086441 : Int) = (477935094349216343401 : Int) * 115577226771 * 115577226771 := rfl
  have hBridge8 : (q11EdgeS004G021082F04LogY * q11EdgeS004G021082F04LogY) = N3.frac (477935094349216343401) (13358095348075159086441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082F04LogY ^ 2) = (q11EdgeS004G021082F04LogY * q11EdgeS004G021082F04LogY) := pow_two q11EdgeS004G021082F04LogY
  have hBridge10 : (q11EdgeS004G021082F04LogY ^ 2) = N3.frac (477935094349216343401) (13358095348075159086441) := hBridge9.trans hBridge8
  have hInt11 : (178438711328267205589900552841210645710046481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13358095348075159086441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2383601319710652350420552051522480963195034293777881197287606864121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (228421954410594327941338483886365156246801 : Int) * (477935094349216343401 : Int) * (2383601319710652350420552051522480963195034293777881197287606864121 : Int) = (109170868332659794392288110160912685641577122599857878323710201 : Int) * 178438711328267205589900552841210645710046481 * 13358095348075159086441 := rfl
  have hBridge15 : (q11EdgeS004G021082F04LogP2 * (q11EdgeS004G021082F04LogY ^ 2)) = N3.frac (109170868332659794392288110160912685641577122599857878323710201) (2383601319710652350420552051522480963195034293777881197287606864121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2383601319710652350420552051522480963195034293777881197287606864121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2383601319710652350420552051522480963195034293777881197287606864121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (109170868332659794392288110160912685641577122599857878323710201 : Int) * 2383601319710652350420552051522480963195034293777881197287606864121 = (109170868332659794392288110160912685641577122599857878323710201 : Int) * 2383601319710652350420552051522480963195034293777881197287606864121 := rfl
  have hBridge19 : (q11EdgeS004G021082F04LogP2 * (q11EdgeS004G021082F04LogY ^ 2)) = q11EdgeS004G021082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082F04LogY ^ 2) 2 q11EdgeS004G021082F04LogP2 q11EdgeS004G021082F04LogP3 q11EdgeS004G021082F04LogP2_exact hBridge19
theorem q11EdgeS004G021082F04LogP4_exact : (q11EdgeS004G021082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G021082F04LogP4 := by
  have hBridge1 : q11EdgeS004G021082F04LogP4 = N3.frac (52176589256755633547942369867041498321982214194598757912340444094181949792822733601) (31840373700492675165827056800148067366217464848782332688812262631028366028146495180483361) := rfl
  have hBridge2 : q11EdgeS004G021082F04LogP3 = N3.frac (109170868332659794392288110160912685641577122599857878323710201) (2383601319710652350420552051522480963195034293777881197287606864121) := rfl
  have hBridge3 : q11EdgeS004G021082F04LogY = N3.frac (-21861726701) (115577226771) := rfl
  have hInt4 : (115577226771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (115577226771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13358095348075159086441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-21861726701 : Int) * (-21861726701 : Int) * (13358095348075159086441 : Int) = (477935094349216343401 : Int) * 115577226771 * 115577226771 := rfl
  have hBridge8 : (q11EdgeS004G021082F04LogY * q11EdgeS004G021082F04LogY) = N3.frac (477935094349216343401) (13358095348075159086441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082F04LogY ^ 2) = (q11EdgeS004G021082F04LogY * q11EdgeS004G021082F04LogY) := pow_two q11EdgeS004G021082F04LogY
  have hBridge10 : (q11EdgeS004G021082F04LogY ^ 2) = N3.frac (477935094349216343401) (13358095348075159086441) := hBridge9.trans hBridge8
  have hInt11 : (2383601319710652350420552051522480963195034293777881197287606864121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13358095348075159086441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (31840373700492675165827056800148067366217464848782332688812262631028366028146495180483361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (109170868332659794392288110160912685641577122599857878323710201 : Int) * (477935094349216343401 : Int) * (31840373700492675165827056800148067366217464848782332688812262631028366028146495180483361 : Int) = (52176589256755633547942369867041498321982214194598757912340444094181949792822733601 : Int) * 2383601319710652350420552051522480963195034293777881197287606864121 * 13358095348075159086441 := rfl
  have hBridge15 : (q11EdgeS004G021082F04LogP3 * (q11EdgeS004G021082F04LogY ^ 2)) = N3.frac (52176589256755633547942369867041498321982214194598757912340444094181949792822733601) (31840373700492675165827056800148067366217464848782332688812262631028366028146495180483361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31840373700492675165827056800148067366217464848782332688812262631028366028146495180483361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (31840373700492675165827056800148067366217464848782332688812262631028366028146495180483361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (52176589256755633547942369867041498321982214194598757912340444094181949792822733601 : Int) * 31840373700492675165827056800148067366217464848782332688812262631028366028146495180483361 = (52176589256755633547942369867041498321982214194598757912340444094181949792822733601 : Int) * 31840373700492675165827056800148067366217464848782332688812262631028366028146495180483361 := rfl
  have hBridge19 : (q11EdgeS004G021082F04LogP3 * (q11EdgeS004G021082F04LogY ^ 2)) = q11EdgeS004G021082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082F04LogY ^ 2) 3 q11EdgeS004G021082F04LogP3 q11EdgeS004G021082F04LogP4 q11EdgeS004G021082F04LogP3_exact hBridge19
theorem q11EdgeS004G021082F04LogP5_exact : (q11EdgeS004G021082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G021082F04LogP5 := by
  have hBridge1 : q11EdgeS004G021082F04LogP5 = N3.frac (24937023109247811566145492733206804634863930397350597834313010390678541407750699873957018036326357317001) (425326747809525842839978608031665394167159075009649431398784927433046317497331189383951655235785766825561208201) := rfl
  have hBridge2 : q11EdgeS004G021082F04LogP4 = N3.frac (52176589256755633547942369867041498321982214194598757912340444094181949792822733601) (31840373700492675165827056800148067366217464848782332688812262631028366028146495180483361) := rfl
  have hBridge3 : q11EdgeS004G021082F04LogY = N3.frac (-21861726701) (115577226771) := rfl
  have hInt4 : (115577226771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (115577226771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13358095348075159086441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-21861726701 : Int) * (-21861726701 : Int) * (13358095348075159086441 : Int) = (477935094349216343401 : Int) * 115577226771 * 115577226771 := rfl
  have hBridge8 : (q11EdgeS004G021082F04LogY * q11EdgeS004G021082F04LogY) = N3.frac (477935094349216343401) (13358095348075159086441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082F04LogY ^ 2) = (q11EdgeS004G021082F04LogY * q11EdgeS004G021082F04LogY) := pow_two q11EdgeS004G021082F04LogY
  have hBridge10 : (q11EdgeS004G021082F04LogY ^ 2) = N3.frac (477935094349216343401) (13358095348075159086441) := hBridge9.trans hBridge8
  have hInt11 : (31840373700492675165827056800148067366217464848782332688812262631028366028146495180483361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13358095348075159086441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (425326747809525842839978608031665394167159075009649431398784927433046317497331189383951655235785766825561208201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (52176589256755633547942369867041498321982214194598757912340444094181949792822733601 : Int) * (477935094349216343401 : Int) * (425326747809525842839978608031665394167159075009649431398784927433046317497331189383951655235785766825561208201 : Int) = (24937023109247811566145492733206804634863930397350597834313010390678541407750699873957018036326357317001 : Int) * 31840373700492675165827056800148067366217464848782332688812262631028366028146495180483361 * 13358095348075159086441 := rfl
  have hBridge15 : (q11EdgeS004G021082F04LogP4 * (q11EdgeS004G021082F04LogY ^ 2)) = N3.frac (24937023109247811566145492733206804634863930397350597834313010390678541407750699873957018036326357317001) (425326747809525842839978608031665394167159075009649431398784927433046317497331189383951655235785766825561208201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (425326747809525842839978608031665394167159075009649431398784927433046317497331189383951655235785766825561208201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (425326747809525842839978608031665394167159075009649431398784927433046317497331189383951655235785766825561208201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24937023109247811566145492733206804634863930397350597834313010390678541407750699873957018036326357317001 : Int) * 425326747809525842839978608031665394167159075009649431398784927433046317497331189383951655235785766825561208201 = (24937023109247811566145492733206804634863930397350597834313010390678541407750699873957018036326357317001 : Int) * 425326747809525842839978608031665394167159075009649431398784927433046317497331189383951655235785766825561208201 := rfl
  have hBridge19 : (q11EdgeS004G021082F04LogP4 * (q11EdgeS004G021082F04LogY ^ 2)) = q11EdgeS004G021082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082F04LogY ^ 2) 4 q11EdgeS004G021082F04LogP4 q11EdgeS004G021082F04LogP5 q11EdgeS004G021082F04LogP4_exact hBridge19
theorem q11EdgeS004G021082F04LogP6_exact : (q11EdgeS004G021082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G021082F04LogP6 := by
  have hBridge1 : q11EdgeS004G021082F04LogP6 = N3.frac (11918278492506941115677789789812315110851225814985776061448333800392024549009501758476301937333194426266156622415250231460401) (5681555251326363521130782912592538271648556770487778970801001916519501371132939003741810237311763458951173355444437373963515357102641) := rfl
  have hBridge2 : q11EdgeS004G021082F04LogP5 = N3.frac (24937023109247811566145492733206804634863930397350597834313010390678541407750699873957018036326357317001) (425326747809525842839978608031665394167159075009649431398784927433046317497331189383951655235785766825561208201) := rfl
  have hBridge3 : q11EdgeS004G021082F04LogY = N3.frac (-21861726701) (115577226771) := rfl
  have hInt4 : (115577226771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (115577226771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13358095348075159086441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-21861726701 : Int) * (-21861726701 : Int) * (13358095348075159086441 : Int) = (477935094349216343401 : Int) * 115577226771 * 115577226771 := rfl
  have hBridge8 : (q11EdgeS004G021082F04LogY * q11EdgeS004G021082F04LogY) = N3.frac (477935094349216343401) (13358095348075159086441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082F04LogY ^ 2) = (q11EdgeS004G021082F04LogY * q11EdgeS004G021082F04LogY) := pow_two q11EdgeS004G021082F04LogY
  have hBridge10 : (q11EdgeS004G021082F04LogY ^ 2) = N3.frac (477935094349216343401) (13358095348075159086441) := hBridge9.trans hBridge8
  have hInt11 : (425326747809525842839978608031665394167159075009649431398784927433046317497331189383951655235785766825561208201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13358095348075159086441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5681555251326363521130782912592538271648556770487778970801001916519501371132939003741810237311763458951173355444437373963515357102641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24937023109247811566145492733206804634863930397350597834313010390678541407750699873957018036326357317001 : Int) * (477935094349216343401 : Int) * (5681555251326363521130782912592538271648556770487778970801001916519501371132939003741810237311763458951173355444437373963515357102641 : Int) = (11918278492506941115677789789812315110851225814985776061448333800392024549009501758476301937333194426266156622415250231460401 : Int) * 425326747809525842839978608031665394167159075009649431398784927433046317497331189383951655235785766825561208201 * 13358095348075159086441 := rfl
  have hBridge15 : (q11EdgeS004G021082F04LogP5 * (q11EdgeS004G021082F04LogY ^ 2)) = N3.frac (11918278492506941115677789789812315110851225814985776061448333800392024549009501758476301937333194426266156622415250231460401) (5681555251326363521130782912592538271648556770487778970801001916519501371132939003741810237311763458951173355444437373963515357102641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5681555251326363521130782912592538271648556770487778970801001916519501371132939003741810237311763458951173355444437373963515357102641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5681555251326363521130782912592538271648556770487778970801001916519501371132939003741810237311763458951173355444437373963515357102641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11918278492506941115677789789812315110851225814985776061448333800392024549009501758476301937333194426266156622415250231460401 : Int) * 5681555251326363521130782912592538271648556770487778970801001916519501371132939003741810237311763458951173355444437373963515357102641 = (11918278492506941115677789789812315110851225814985776061448333800392024549009501758476301937333194426266156622415250231460401 : Int) * 5681555251326363521130782912592538271648556770487778970801001916519501371132939003741810237311763458951173355444437373963515357102641 := rfl
  have hBridge19 : (q11EdgeS004G021082F04LogP5 * (q11EdgeS004G021082F04LogY ^ 2)) = q11EdgeS004G021082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082F04LogY ^ 2) 5 q11EdgeS004G021082F04LogP5 q11EdgeS004G021082F04LogP6 q11EdgeS004G021082F04LogP5_exact hBridge19
def q11EdgeS004G021082F04LogPositive : QI := ⟨((1037929860761 : Rat) / 274877906944), ((4151719444857 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G021082F04LogPositive_exact : logPos q11EdgeS004G021082F04LogArgument q11EdgeS004G021082F04LogK = q11EdgeS004G021082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G021082F04LogArgument q11EdgeS004G021082F04LogK q11EdgeS004G021082F04LogDown q11EdgeS004G021082F04LogUp q11EdgeS004G021082F04LogY q11EdgeS004G021082F04LogH0 q11EdgeS004G021082F04LogP6 q11EdgeS004G021082F04LogPositive
    q11EdgeS004G021082F04LogDown_exact q11EdgeS004G021082F04LogUp_exact q11EdgeS004G021082F04LogY_exact q11EdgeS004G021082F04LogH0_exact q11EdgeS004G021082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G021082F04LogDown = N3.frac (46857750035) (68719476736) := rfl
  have hBridge5 : q11EdgeS004G021082F04LogUp = N3.frac (749724000561) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G021082F04LogY = N3.frac (-21861726701) (115577226771) := rfl
  have hBridge7 : q11EdgeS004G021082F04LogH0 = N3.frac (55248917800654970219299683871953594462324222950461841431655790933895099123118246009611185041740946285389358958884) (54583599302222483164463921364063725584785414626238343696177399020574277412157502637607129088592506742613688385795) := rfl
  have hBridge8 : q11EdgeS004G021082F04LogP6 = N3.frac (11918278492506941115677789789812315110851225814985776061448333800392024549009501758476301937333194426266156622415250231460401) (5681555251326363521130782912592538271648556770487778970801001916519501371132939003741810237311763458951173355444437373963515357102641) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt11 : (0 : Int) * 68719476736 < (46857750035 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46857750034 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G021082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (115577226771 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 115577226770 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-21861726701 : Int) * 1 < (0 : Int) * 115577226771 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21861726700 rfl
  have hBridge16 : q11EdgeS004G021082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G021082F04LogY) = N3.frac (21861726701) (115577226771) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-21861726701) (115577226771))
  have hInt18 : (115577226771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (54583599302222483164463921364063725584785414626238343696177399020574277412157502637607129088592506742613688385795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6308621034530365300993976328142304862007858453630009256068533572445866555114390714715749791478526701002408791813757650117945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-21861726701 : Int) * (55248917800654970219299683871953594462324222950461841431655790933895099123118246009611185041740946285389358958884 : Int) * (6308621034530365300993976328142304862007858453630009256068533572445866555114390714715749791478526701002408791813757650117945 : Int) = (-1207836741483932957731623724424346961089919203395188639108057471300808214432915845168603546655279844932303314932707903961684 : Int) * 115577226771 * 54583599302222483164463921364063725584785414626238343696177399020574277412157502637607129088592506742613688385795 := rfl
  have hBridge22 : (q11EdgeS004G021082F04LogY * q11EdgeS004G021082F04LogH0) = N3.frac (-1207836741483932957731623724424346961089919203395188639108057471300808214432915845168603546655279844932303314932707903961684) (6308621034530365300993976328142304862007858453630009256068533572445866555114390714715749791478526701002408791813757650117945) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6308621034530365300993976328142304862007858453630009256068533572445866555114390714715749791478526701002408791813757650117945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6308621034530365300993976328142304862007858453630009256068533572445866555114390714715749791478526701002408791813757650117945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1207836741483932957731623724424346961089919203395188639108057471300808214432915845168603546655279844932303314932707903961684 : Int) * (6308621034530365300993976328142304862007858453630009256068533572445866555114390714715749791478526701002408791813757650117945 : Int) = (-2415673482967865915463247448848693922179838406790377278216114942601616428865831690337207093310559689864606629865415807923368 : Int) * 1 * 6308621034530365300993976328142304862007858453630009256068533572445866555114390714715749791478526701002408791813757650117945 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G021082F04LogY * q11EdgeS004G021082F04LogH0)) = N3.frac (-2415673482967865915463247448848693922179838406790377278216114942601616428865831690337207093310559689864606629865415807923368) (6308621034530365300993976328142304862007858453630009256068533572445866555114390714715749791478526701002408791813757650117945) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (115577226771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (5681555251326363521130782912592538271648556770487778970801001916519501371132939003741810237311763458951173355444437373963515357102641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (656658399694513015212514547037479667344821645877533430392392386019580021015277124423178019331831010721111112718734725861088945508192984380002211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (21861726701 : Int) * (11918278492506941115677789789812315110851225814985776061448333800392024549009501758476301937333194426266156622415250231460401 : Int) * (656658399694513015212514547037479667344821645877533430392392386019580021015277124423178019331831010721111112718734725861088945508192984380002211 : Int) = (260554147149593023016447866760605067037522018238055026457771655775991127350528507695987823139135125322327211964903451094714278765867101 : Int) * 115577226771 * 5681555251326363521130782912592538271648556770487778970801001916519501371132939003741810237311763458951173355444437373963515357102641 := rfl
  have hBridge32 : ((-q11EdgeS004G021082F04LogY) * q11EdgeS004G021082F04LogP6) = N3.frac (260554147149593023016447866760605067037522018238055026457771655775991127350528507695987823139135125322327211964903451094714278765867101) (656658399694513015212514547037479667344821645877533430392392386019580021015277124423178019331831010721111112718734725861088945508192984380002211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (115577226771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (115577226771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (13358095348075159086441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-21861726701 : Int) * (-21861726701 : Int) * (13358095348075159086441 : Int) = (477935094349216343401 : Int) * 115577226771 * 115577226771 := rfl
  have hBridge37 : (q11EdgeS004G021082F04LogY * q11EdgeS004G021082F04LogY) = N3.frac (477935094349216343401) (13358095348075159086441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G021082F04LogY ^ 2) = (q11EdgeS004G021082F04LogY * q11EdgeS004G021082F04LogY) := pow_two q11EdgeS004G021082F04LogY
  have hBridge39 : (q11EdgeS004G021082F04LogY ^ 2) = N3.frac (477935094349216343401) (13358095348075159086441) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (13358095348075159086441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (13358095348075159086441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 13358095348075159086441 - (477935094349216343401 : Int) * 1) * (13358095348075159086441 : Int) = (12880160253725942743040 : Int) * 1 * 13358095348075159086441 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G021082F04LogY ^ 2)) = N3.frac (12880160253725942743040) (13358095348075159086441) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (656658399694513015212514547037479667344821645877533430392392386019580021015277124423178019331831010721111112718734725861088945508192984380002211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (13358095348075159086441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (633164025232032072701608918744973009030732884418876900539482442039670083832244873357846224366601157517662368842812080152731382932803822645411840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (12880160253725942743040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (260554147149593023016447866760605067037522018238055026457771655775991127350528507695987823139135125322327211964903451094714278765867101 : Int) * 13358095348075159086441 * (633164025232032072701608918744973009030732884418876900539482442039670083832244873357846224366601157517662368842812080152731382932803822645411840 : Int) = (260554147149593023016447866760605067037522018238055026457771655775991127350528507695987823139135125322327211964903451094714278765867101 : Int) * 656658399694513015212514547037479667344821645877533430392392386019580021015277124423178019331831010721111112718734725861088945508192984380002211 * (12880160253725942743040 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G021082F04LogY) * q11EdgeS004G021082F04LogP6) / ((1 : Rat) - (q11EdgeS004G021082F04LogY ^ 2))) = N3.frac (260554147149593023016447866760605067037522018238055026457771655775991127350528507695987823139135125322327211964903451094714278765867101) (633164025232032072701608918744973009030732884418876900539482442039670083832244873357846224366601157517662368842812080152731382932803822645411840) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (633164025232032072701608918744973009030732884418876900539482442039670083832244873357846224366601157517662368842812080152731382932803822645411840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (316582012616016036350804459372486504515366442209438450269741221019835041916122436678923112183300578758831184421406040076365691466401911322705920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (260554147149593023016447866760605067037522018238055026457771655775991127350528507695987823139135125322327211964903451094714278765867101 : Int) * (316582012616016036350804459372486504515366442209438450269741221019835041916122436678923112183300578758831184421406040076365691466401911322705920 : Int) = (260554147149593023016447866760605067037522018238055026457771655775991127350528507695987823139135125322327211964903451094714278765867101 : Int) * 1 * 633164025232032072701608918744973009030732884418876900539482442039670083832244873357846224366601157517662368842812080152731382932803822645411840 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G021082F04LogY) * q11EdgeS004G021082F04LogP6) / ((1 : Rat) - (q11EdgeS004G021082F04LogY ^ 2)))) = N3.frac (260554147149593023016447866760605067037522018238055026457771655775991127350528507695987823139135125322327211964903451094714278765867101) (316582012616016036350804459372486504515366442209438450269741221019835041916122436678923112183300578758831184421406040076365691466401911322705920) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS004G021082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS004G021082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G021082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G021082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((749724000561 : Int) * 68719476736 - (46857750035 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge71 : (q11EdgeS004G021082F04LogUp - q11EdgeS004G021082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (749724000560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (46857750035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 68719476736 * (749724000560 : Int) = (1 : Int) * 1099511627776 * (46857750035 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G021082F04LogUp - q11EdgeS004G021082F04LogDown) / q11EdgeS004G021082F04LogDown) = N3.frac (1) (749724000560) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (6308621034530365300993976328142304862007858453630009256068533572445866555114390714715749791478526701002408791813757650117945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (316582012616016036350804459372486504515366442209438450269741221019835041916122436678923112183300578758831184421406040076365691466401911322705920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (24376814971433234799011943371681460847683216050126760670770074018527298227541427624277079638114144564430001200448265085880158242912947171848355840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-2415673482967865915463247448848693922179838406790377278216114942601616428865831690337207093310559689864606629865415807923368 : Int) * 316582012616016036350804459372486504515366442209438450269741221019835041916122436678923112183300578758831184421406040076365691466401911322705920 - (260554147149593023016447866760605067037522018238055026457771655775991127350528507695987823139135125322327211964903451094714278765867101 : Int) * 6308621034530365300993976328142304862007858453630009256068533572445866555114390714715749791478526701002408791813757650117945) * (24376814971433234799011943371681460847683216050126760670770074018527298227541427624277079638114144564430001200448265085880158242912947171848355840 : Int) = (-9334278494453395233048021125009758342390669978157056677619099918668841112749407843584062051701867906453962510218428016785820810630850924582374393 : Int) * 6308621034530365300993976328142304862007858453630009256068533572445866555114390714715749791478526701002408791813757650117945 * 316582012616016036350804459372486504515366442209438450269741221019835041916122436678923112183300578758831184421406040076365691466401911322705920 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G021082F04LogY * q11EdgeS004G021082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS004G021082F04LogY) * q11EdgeS004G021082F04LogP6) / ((1 : Rat) - (q11EdgeS004G021082F04LogY ^ 2))))) = N3.frac (-9334278494453395233048021125009758342390669978157056677619099918668841112749407843584062051701867906453962510218428016785820810630850924582374393) (24376814971433234799011943371681460847683216050126760670770074018527298227541427624277079638114144564430001200448265085880158242912947171848355840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G021082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (24376814971433234799011943371681460847683216050126760670770074018527298227541427624277079638114144564430001200448265085880158242912947171848355840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2324754235404323081875986420791765293854066472065616671635634805538873503450529825618465389071859795039177055401636608684554886142058102784000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-9334278494453395233048021125009758342390669978157056677619099918668841112749407843584062051701867906453962510218428016785820810630850924582374393 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 24376814971433234799011943371681460847683216050126760670770074018527298227541427624277079638114144564430001200448265085880158242912947171848355840) * (2324754235404323081875986420791765293854066472065616671635634805538873503450529825618465389071859795039177055401636608684554886142058102784000000000000000000000 : Int) = (8778194896357447388926581853326239294960924285145841335675368213894794405717486293998413454116250467744616481177301821782305489466319531631897406102295236185943 : Int) * 24376814971433234799011943371681460847683216050126760670770074018527298227541427624277079638114144564430001200448265085880158242912947171848355840 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G021082F04LogY * q11EdgeS004G021082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS004G021082F04LogY) * q11EdgeS004G021082F04LogP6) / ((1 : Rat) - (q11EdgeS004G021082F04LogY ^ 2))))) + ((q11EdgeS004G021082F04LogK : Rat) * L2.lo)) = N3.frac (8778194896357447388926581853326239294960924285145841335675368213894794405717486293998413454116250467744616481177301821782305489466319531631897406102295236185943) (2324754235404323081875986420791765293854066472065616671635634805538873503450529825618465389071859795039177055401636608684554886142058102784000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (6308621034530365300993976328142304862007858453630009256068533572445866555114390714715749791478526701002408791813757650117945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (316582012616016036350804459372486504515366442209438450269741221019835041916122436678923112183300578758831184421406040076365691466401911322705920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (24376814971433234799011943371681460847683216050126760670770074018527298227541427624277079638114144564430001200448265085880158242912947171848355840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-2415673482967865915463247448848693922179838406790377278216114942601616428865831690337207093310559689864606629865415807923368 : Int) * 316582012616016036350804459372486504515366442209438450269741221019835041916122436678923112183300578758831184421406040076365691466401911322705920 + (260554147149593023016447866760605067037522018238055026457771655775991127350528507695987823139135125322327211964903451094714278765867101 : Int) * 6308621034530365300993976328142304862007858453630009256068533572445866555114390714715749791478526701002408791813757650117945) * (24376814971433234799011943371681460847683216050126760670770074018527298227541427624277079638114144564430001200448265085880158242912947171848355840 : Int) = (-9334278454328056572010695580476786861257489654378665868958625844172006123246774231602671866519743143027153210580037374190689342044851994638840839 : Int) * 6308621034530365300993976328142304862007858453630009256068533572445866555114390714715749791478526701002408791813757650117945 * 316582012616016036350804459372486504515366442209438450269741221019835041916122436678923112183300578758831184421406040076365691466401911322705920 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G021082F04LogY * q11EdgeS004G021082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G021082F04LogY) * q11EdgeS004G021082F04LogP6) / ((1 : Rat) - (q11EdgeS004G021082F04LogY ^ 2))))) = N3.frac (-9334278454328056572010695580476786861257489654378665868958625844172006123246774231602671866519743143027153210580037374190689342044851994638840839) (24376814971433234799011943371681460847683216050126760670770074018527298227541427624277079638114144564430001200448265085880158242912947171848355840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (24376814971433234799011943371681460847683216050126760670770074018527298227541427624277079638114144564430001200448265085880158242912947171848355840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (749724000560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (4875362994286646959802388674336292169536643210025352134154014803705459645508285524855415927622828912886000240089653017176031648582589434369671168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-9334278454328056572010695580476786861257489654378665868958625844172006123246774231602671866519743143027153210580037374190689342044851994638840839 : Int) * 749724000560 + (1 : Int) * 24376814971433234799011943371681460847683216050126760670770074018527298227541427624277079638114144564430001200448265085880158242912947171848355840) * (4875362994286646959802388674336292169536643210025352134154014803705459645508285524855415927622828912886000240089653017176031648582589434369671168 : Int) = (-1866855690859108437355859370730548814342129283559800643002924043497043230754554915860231215785867777895706060115911126955402757617740066691513755 : Int) * 24376814971433234799011943371681460847683216050126760670770074018527298227541427624277079638114144564430001200448265085880158242912947171848355840 * 749724000560 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G021082F04LogY * q11EdgeS004G021082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G021082F04LogY) * q11EdgeS004G021082F04LogP6) / ((1 : Rat) - (q11EdgeS004G021082F04LogY ^ 2))))) + ((q11EdgeS004G021082F04LogUp - q11EdgeS004G021082F04LogDown) / q11EdgeS004G021082F04LogDown)) = N3.frac (-1866855690859108437355859370730548814342129283559800643002924043497043230754554915860231215785867777895706060115911126955402757617740066691513755) (4875362994286646959802388674336292169536643210025352134154014803705459645508285524855415927622828912886000240089653017176031648582589434369671168) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G021082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (4875362994286646959802388674336292169536643210025352134154014803705459645508285524855415927622828912886000240089653017176031648582589434369671168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2324754235404323081875986420791765293854066472065616671635634805538873503450529825618465389071859795039177055401636608684554886142058102784000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1866855690859108437355859370730548814342129283559800643002924043497043230754554915860231215785867777895706060115911126955402757617740066691513755 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 4875362994286646959802388674336292169536643210025352134154014803705459645508285524855415927622828912886000240089653017176031648582589434369671168) * (2324754235404323081875986420791765293854066472065616671635634805538873503450529825618465389071859795039177055401636608684554886142058102784000000000000000000000 : Int) = (8778194900187198694164827355911232054615359940795803019682114410401712885923141745619857179906062325227631034959531936661473716637725341190774070021503541833897 : Int) * 4875362994286646959802388674336292169536643210025352134154014803705459645508285524855415927622828912886000240089653017176031648582589434369671168 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G021082F04LogY * q11EdgeS004G021082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G021082F04LogY) * q11EdgeS004G021082F04LogP6) / ((1 : Rat) - (q11EdgeS004G021082F04LogY ^ 2))))) + ((q11EdgeS004G021082F04LogUp - q11EdgeS004G021082F04LogDown) / q11EdgeS004G021082F04LogDown)) + ((q11EdgeS004G021082F04LogK : Rat) * L2.hi)) = N3.frac (8778194900187198694164827355911232054615359940795803019682114410401712885923141745619857179906062325227631034959531936661473716637725341190774070021503541833897) (2324754235404323081875986420791765293854066472065616671635634805538873503450529825618465389071859795039177055401636608684554886142058102784000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2324754235404323081875986420791765293854066472065616671635634805538873503450529825618465389071859795039177055401636608684554886142058102784000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4151719443044 : Int) * 2324754235404323081875986420791765293854066472065616671635634805538873503450529825618465389071859795039177055401636608684554886142058102784000000000000000000000 ≤ (8778194896357447388926581853326239294960924285145841335675368213894794405717486293998413454116250467744616481177301821782305489466319531631897406102295236185943 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1936300102943017298741419873606605455377152359951357812401989806489216477759708537404726970296492067905718197591776858459109398053652792470750708536565739552768 rfl
  have hInt115 : (8778194896357447388926581853326239294960924285145841335675368213894794405717486293998413454116250467744616481177301821782305489466319531631897406102295236185943 : Int) * 1099511627776 < ((4151719443044 : Int)+1) * 2324754235404323081875986420791765293854066472065616671635634805538873503450529825618465389071859795039177055401636608684554886142058102784000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 388454132461305783134566547185159838476914112114258859233644999049657025690821288213738418775367727133458857809859750225445488088405310313249291463434260447231 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G021082F04LogY * q11EdgeS004G021082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS004G021082F04LogY) * q11EdgeS004G021082F04LogP6) / ((1 : Rat) - (q11EdgeS004G021082F04LogY ^ 2))))) + ((q11EdgeS004G021082F04LogK : Rat) * L2.lo))) = N3.frac (4151719443044) 1099511627776 := root129_rdn_cert (4151719443044 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2324754235404323081875986420791765293854066472065616671635634805538873503450529825618465389071859795039177055401636608684554886142058102784000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4151719444857 : Int)-1) * 2324754235404323081875986420791765293854066472065616671635634805538873503450529825618465389071859795039177055401636608684554886142058102784000000000000000000000 < (8778194900187198694164827355911232054615359940795803019682114410401712885923141745619857179906062325227631034959531936661473716637725341190774070021503541833897 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 337717150073540976990630355750779994151887431341605095250425586706689078701674007083668630022001757515024844027976932218209538987911803691962604737402683523071 rfl
  have hInt119 : (8778194900187198694164827355911232054615359940795803019682114410401712885923141745619857179906062325227631034959531936661473716637725341190774070021503541833897 : Int) * 1099511627776 ≤ (4151719444857 : Int) * 2324754235404323081875986420791765293854066472065616671635634805538873503450529825618465389071859795039177055401636608684554886142058102784000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1987037085330782104885356065040985299702179040724011576385209218832184424748855818534796759049858037524152211373659676466345347154146299092037395262597316476928 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G021082F04LogY * q11EdgeS004G021082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G021082F04LogY) * q11EdgeS004G021082F04LogP6) / ((1 : Rat) - (q11EdgeS004G021082F04LogY ^ 2))))) + ((q11EdgeS004G021082F04LogUp - q11EdgeS004G021082F04LogDown) / q11EdgeS004G021082F04LogDown)) + ((q11EdgeS004G021082F04LogK : Rat) * L2.hi))) = N3.frac (4151719444857) 1099511627776 := root129_rup_cert (4151719444857 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G021082F04LogPositive.lo = N3.frac (1037929860761) (274877906944) := rfl
  have hBridge122 : q11EdgeS004G021082F04LogPositive.hi = N3.frac (4151719444857) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4151719443044 : Int) * 274877906944 = (1037929860761 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G021082F04LogY * q11EdgeS004G021082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS004G021082F04LogY) * q11EdgeS004G021082F04LogP6) / ((1 : Rat) - (q11EdgeS004G021082F04LogY ^ 2))))) + ((q11EdgeS004G021082F04LogK : Rat) * L2.lo))) = q11EdgeS004G021082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4151719444857 : Int) * 1099511627776 = (4151719444857 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G021082F04LogY * q11EdgeS004G021082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G021082F04LogY) * q11EdgeS004G021082F04LogP6) / ((1 : Rat) - (q11EdgeS004G021082F04LogY ^ 2))))) + ((q11EdgeS004G021082F04LogUp - q11EdgeS004G021082F04LogDown) / q11EdgeS004G021082F04LogDown)) + ((q11EdgeS004G021082F04LogK : Rat) * L2.hi))) = q11EdgeS004G021082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G021082F04LogValue : QI := ⟨((1037929860761 : Rat) / 274877906944), ((4151719444857 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G021082F04LogValue_exact : logI q11EdgeS004G021082F04LogArgument = q11EdgeS004G021082F04LogValue := by
  refine q11LogI082_exact q11EdgeS004G021082F04LogArgument q11EdgeS004G021082F04LogK q11EdgeS004G021082F04LogPositive q11EdgeS004G021082F04LogValue q11EdgeS004G021082F04LogK_exact q11EdgeS004G021082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G021082F04LogArgument = N3.frac (91293678256867232077142740601194755898794521) (2091987782978873614109490186272388025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2091987782978873614109490186272388025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2091987782978873614109490186272388024999999 rfl
  have hInt7 : (0 : Int) * 2091987782978873614109490186272388025000000 < (91293678256867232077142740601194755898794521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91293678256867232077142740601194755898794520 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G021082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G021082F04LogPositive.lo = N3.frac (1037929860761) (274877906944) := rfl
  have hBridge10 : q11EdgeS004G021082F04LogPositive.hi = N3.frac (4151719444857) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G021082F04LogValue.lo = N3.frac (1037929860761) (274877906944) := rfl
  have hBridge12 : q11EdgeS004G021082F04LogValue.hi = N3.frac (4151719444857) (1099511627776) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1037929860761 : Int) * 274877906944 = (1037929860761 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS004G021082F04LogPositive.lo = q11EdgeS004G021082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4151719444857 : Int) * 1099511627776 = (4151719444857 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G021082F04LogPositive.hi = q11EdgeS004G021082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G021082F04AtanMagnitude : Rat := ((9487172641053044374789 : Rat) / 1134563147525000000000)
def q11EdgeS004G021082F04AtanReduced : Rat := ((1134563147525000000000 : Rat) / 9487172641053044374789)
def q11EdgeS004G021082F04AtanRatio : Rat := ((1134563147525000000000 : Rat) / 9487172641053044374789)
def q11EdgeS004G021082F04AtanDown : Rat := ((131489688271 : Rat) / 1099511627776)
def q11EdgeS004G021082F04AtanUp : Rat := ((8218105517 : Rat) / 68719476736)
def q11EdgeS004G021082F04AtanIndex : Nat := 0
theorem q11EdgeS004G021082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G021082F04AtanArgument = q11EdgeS004G021082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS004G021082F04AtanArgument = N3.frac (9487172641053044374789) (1134563147525000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1134563147525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1134563147524999999999 rfl
  have hInt5 : (0 : Int) * 1134563147525000000000 ≤ (9487172641053044374789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9487172641053044374789 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G021082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G021082F04AtanMagnitude = N3.frac (9487172641053044374789) (1134563147525000000000) := rfl
  have hInt8 : (1134563147525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1134563147525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9487172641053044374789 : Int) * 1134563147525000000000 = (9487172641053044374789 : Int) * 1134563147525000000000 := rfl
  have hBridge11 : q11EdgeS004G021082F04AtanArgument = q11EdgeS004G021082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G021082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS004G021082F04AtanMagnitude = q11EdgeS004G021082F04AtanReduced := by
  have hBridge1 : q11EdgeS004G021082F04AtanMagnitude = N3.frac (9487172641053044374789) (1134563147525000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1134563147525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1134563147524999999999 rfl
  have hInt5 : (1 : Int) * 1134563147525000000000 < (9487172641053044374789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8352609493528044374788 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G021082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1134563147525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9487172641053044374789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9487172641053044374789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1134563147525000000000 * (9487172641053044374789 : Int) = (1134563147525000000000 : Int) * 1 * (9487172641053044374789 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G021082F04AtanMagnitude) = N3.frac (1134563147525000000000) (9487172641053044374789) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G021082F04AtanReduced = N3.frac (1134563147525000000000) (9487172641053044374789) := rfl
  have hInt14 : (9487172641053044374789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9487172641053044374789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1134563147525000000000 : Int) * 9487172641053044374789 = (1134563147525000000000 : Int) * 9487172641053044374789 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G021082F04AtanMagnitude) = q11EdgeS004G021082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G021082F04AtanIndex_exact : atIdx q11EdgeS004G021082F04AtanReduced = q11EdgeS004G021082F04AtanIndex := by
  have hBridge1 : q11EdgeS004G021082F04AtanReduced = N3.frac (1134563147525000000000) (9487172641053044374789) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (9487172641053044374789 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9487172641053044374788 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1134563147525000000000 : Int) * 8 < (1 : Int) * 9487172641053044374789 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 410667460853044374788 rfl
  have hBridge13 : q11EdgeS004G021082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS004G021082F04AtanIndex]
theorem q11EdgeS004G021082F04AtanRatio_exact : (q11EdgeS004G021082F04AtanReduced - (q11EdgeS004G021082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS004G021082F04AtanReduced * ((q11EdgeS004G021082F04AtanIndex : Rat) / 4)) = q11EdgeS004G021082F04AtanRatio := by
  have hBridge1 : q11EdgeS004G021082F04AtanReduced = N3.frac (1134563147525000000000) (9487172641053044374789) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS004G021082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS004G021082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS004G021082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G021082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (9487172641053044374789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9487172641053044374789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1134563147525000000000 : Int) * 1 - (0 : Int) * 9487172641053044374789) * (9487172641053044374789 : Int) = (1134563147525000000000 : Int) * 9487172641053044374789 * 1 := rfl
  have hBridge16 : (q11EdgeS004G021082F04AtanReduced - ((q11EdgeS004G021082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (1134563147525000000000) (9487172641053044374789) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (9487172641053044374789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1134563147525000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 9487172641053044374789 * 1 := rfl
  have hBridge22 : (q11EdgeS004G021082F04AtanReduced * ((q11EdgeS004G021082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G021082F04AtanReduced * ((q11EdgeS004G021082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9487172641053044374789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9487172641053044374789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1134563147525000000000 : Int) * 1 * (9487172641053044374789 : Int) = (1134563147525000000000 : Int) * 9487172641053044374789 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G021082F04AtanReduced - ((q11EdgeS004G021082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G021082F04AtanReduced * ((q11EdgeS004G021082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1134563147525000000000) (9487172641053044374789) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G021082F04AtanRatio = N3.frac (1134563147525000000000) (9487172641053044374789) := rfl
  have hInt35 : (9487172641053044374789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (9487172641053044374789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1134563147525000000000 : Int) * 9487172641053044374789 = (1134563147525000000000 : Int) * 9487172641053044374789 := rfl
  have hBridge38 : ((q11EdgeS004G021082F04AtanReduced - ((q11EdgeS004G021082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G021082F04AtanReduced * ((q11EdgeS004G021082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G021082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G021082F04AtanDown_exact : rdn q11EdgeS004G021082F04AtanRatio = q11EdgeS004G021082F04AtanDown := by
  have hBridge1 : q11EdgeS004G021082F04AtanRatio = N3.frac (1134563147525000000000) (9487172641053044374789) := rfl
  have hInt2 : 0 < (9487172641053044374789 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (131489688271 : Int) * 9487172641053044374789 ≤ (1134563147525000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4650193637864298600181 rfl
  have hInt4 : (1134563147525000000000 : Int) * 1099511627776 < ((131489688271 : Int)+1) * 9487172641053044374789 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4836979003188745774607 rfl
  have hBridge5 : (rdn q11EdgeS004G021082F04AtanRatio) = N3.frac (131489688271) 1099511627776 := root129_rdn_cert (131489688271 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G021082F04AtanDown = N3.frac (131489688271) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (131489688271 : Int) * 1099511627776 = (131489688271 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G021082F04AtanRatio) = q11EdgeS004G021082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G021082F04AtanUp_exact : rup q11EdgeS004G021082F04AtanRatio = q11EdgeS004G021082F04AtanUp := by
  have hBridge1 : q11EdgeS004G021082F04AtanRatio = N3.frac (1134563147525000000000) (9487172641053044374789) := rfl
  have hInt2 : 0 < (9487172641053044374789 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((131489688272 : Int)-1) * 9487172641053044374789 < (1134563147525000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4650193637864298600180 rfl
  have hInt4 : (1134563147525000000000 : Int) * 1099511627776 ≤ (131489688272 : Int) * 9487172641053044374789 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4836979003188745774608 rfl
  have hBridge5 : (rup q11EdgeS004G021082F04AtanRatio) = N3.frac (131489688272) 1099511627776 := root129_rup_cert (131489688272 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G021082F04AtanUp = N3.frac (8218105517) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (131489688272 : Int) * 68719476736 = (8218105517 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G021082F04AtanRatio) = q11EdgeS004G021082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G021082F04AtanH0 : Rat := ((8905203729936203832024920527730559984249468621586305193814239878260698931623966026750960173483625671778185701839076468544293 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G021082F04AtanH1 : Rat := ((2446109163673195064891627946288085334117628389093134613115751923792375480076013862098636230221211067 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G021082F04AtanH2 : Rat := ((1212054519216446816317618858389895267904934208947472043198139363299062568293 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G021082F04AtanH3 : Rat := ((143098058351431975469362235939043469145970868954495 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G021082F04AtanH4 : Rat := ((13142578172666478127042967 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G021082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G021082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G021082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G021082F04AtanP1 : Rat := ((17289538121604754969441 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G021082F04AtanP2 : Rat := ((298928128458424078837394447693785584843852481 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G021082F04AtanP3 : Rat := ((5168329272601886345834370239951773457981185677037778520903867033121 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G021082F04AtanP4 : Rat := ((89358025983656087644126113351308124135431216058819032935992333090272443392954817689855361 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G021082F04AtanP5 : Rat := ((1544958996715770160549889539767685982819458623531236787800202568649750360225324907877830212112438886057265023201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G021082F04AtanP6 : Rat := ((26711627470033543623548049122958680396292513422904771827842987069307024856266626628094903769621481408857303534227180335402958911000641 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G021082F04AtanH6_exact : hsum (-q11EdgeS004G021082F04AtanDown ^ 2) 6 0 = q11EdgeS004G021082F04AtanH6 := by
  have hBridge1 : q11EdgeS004G021082F04AtanDown = N3.frac (131489688271) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (131489688271 : Int) * (131489688271 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17289538121604754969441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G021082F04AtanDown * q11EdgeS004G021082F04AtanDown) = N3.frac (17289538121604754969441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082F04AtanDown ^ 2) = (q11EdgeS004G021082F04AtanDown * q11EdgeS004G021082F04AtanDown) := pow_two q11EdgeS004G021082F04AtanDown
  have hBridge8 : (q11EdgeS004G021082F04AtanDown ^ 2) = N3.frac (17289538121604754969441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G021082F04AtanDown ^ 2)) = N3.frac (-17289538121604754969441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17289538121604754969441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G021082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G021082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G021082F04AtanH5_exact : hsum (-q11EdgeS004G021082F04AtanDown ^ 2) 5 1 = q11EdgeS004G021082F04AtanH5 := by
  have hBridge1 : q11EdgeS004G021082F04AtanDown = N3.frac (131489688271) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (131489688271 : Int) * (131489688271 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17289538121604754969441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G021082F04AtanDown * q11EdgeS004G021082F04AtanDown) = N3.frac (17289538121604754969441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082F04AtanDown ^ 2) = (q11EdgeS004G021082F04AtanDown * q11EdgeS004G021082F04AtanDown) := pow_two q11EdgeS004G021082F04AtanDown
  have hBridge8 : (q11EdgeS004G021082F04AtanDown ^ 2) = N3.frac (17289538121604754969441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G021082F04AtanDown ^ 2)) = N3.frac (-17289538121604754969441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17289538121604754969441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G021082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G021082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-17289538121604754969441 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G021082F04AtanDown ^ 2)) * q11EdgeS004G021082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G021082F04AtanDown ^ 2)) * q11EdgeS004G021082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G021082F04AtanDown ^ 2)) * q11EdgeS004G021082F04AtanH6)) = q11EdgeS004G021082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G021082F04AtanDown ^ 2) 5 0 q11EdgeS004G021082F04AtanH6 q11EdgeS004G021082F04AtanH5 q11EdgeS004G021082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_16bf40cf142dec1d : q11EdgeS004G021082F04AtanH4 = N3.frac (13142578172666478127042967) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G021082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082F04AtanH4_exact : hsum (-q11EdgeS004G021082F04AtanDown ^ 2) 4 2 = q11EdgeS004G021082F04AtanH4 := by
  have hBridge1 : q11EdgeS004G021082F04AtanDown = N3.frac (131489688271) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (131489688271 : Int) * (131489688271 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17289538121604754969441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G021082F04AtanDown * q11EdgeS004G021082F04AtanDown) = N3.frac (17289538121604754969441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082F04AtanDown ^ 2) = (q11EdgeS004G021082F04AtanDown * q11EdgeS004G021082F04AtanDown) := pow_two q11EdgeS004G021082F04AtanDown
  have hBridge8 : (q11EdgeS004G021082F04AtanDown ^ 2) = N3.frac (17289538121604754969441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G021082F04AtanDown ^ 2)) = N3.frac (-17289538121604754969441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17289538121604754969441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G021082F04AtanH4 = N3.frac (13142578172666478127042967) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_16bf40cf142dec1d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G021082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-17289538121604754969441 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-17289538121604754969441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G021082F04AtanDown ^ 2)) * q11EdgeS004G021082F04AtanH5) = N3.frac (-17289538121604754969441) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-17289538121604754969441 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13142578172666478127042967 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G021082F04AtanDown ^ 2)) * q11EdgeS004G021082F04AtanH5)) = N3.frac (13142578172666478127042967) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13142578172666478127042967 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13142578172666478127042967 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G021082F04AtanDown ^ 2)) * q11EdgeS004G021082F04AtanH5)) = q11EdgeS004G021082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G021082F04AtanDown ^ 2) 4 1 q11EdgeS004G021082F04AtanH5 q11EdgeS004G021082F04AtanH4 q11EdgeS004G021082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_0c4a4ebc3da85c3f : q11EdgeS004G021082F04AtanH3 = N3.frac (143098058351431975469362235939043469145970868954495) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G021082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082F04AtanH3_exact : hsum (-q11EdgeS004G021082F04AtanDown ^ 2) 3 3 = q11EdgeS004G021082F04AtanH3 := by
  have hBridge1 : q11EdgeS004G021082F04AtanDown = N3.frac (131489688271) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (131489688271 : Int) * (131489688271 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17289538121604754969441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G021082F04AtanDown * q11EdgeS004G021082F04AtanDown) = N3.frac (17289538121604754969441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082F04AtanDown ^ 2) = (q11EdgeS004G021082F04AtanDown * q11EdgeS004G021082F04AtanDown) := pow_two q11EdgeS004G021082F04AtanDown
  have hBridge8 : (q11EdgeS004G021082F04AtanDown ^ 2) = N3.frac (17289538121604754969441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G021082F04AtanDown ^ 2)) = N3.frac (-17289538121604754969441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17289538121604754969441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G021082F04AtanH3 = N3.frac (143098058351431975469362235939043469145970868954495) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0c4a4ebc3da85c3f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G021082F04AtanH4 = N3.frac (13142578172666478127042967) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_16bf40cf142dec1d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-17289538121604754969441 : Int) * (13142578172666478127042967 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-227229106332487633257508928552649971423778971447 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G021082F04AtanDown ^ 2)) * q11EdgeS004G021082F04AtanH4) = N3.frac (-227229106332487633257508928552649971423778971447) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-227229106332487633257508928552649971423778971447 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143098058351431975469362235939043469145970868954495 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G021082F04AtanDown ^ 2)) * q11EdgeS004G021082F04AtanH4)) = N3.frac (143098058351431975469362235939043469145970868954495) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143098058351431975469362235939043469145970868954495 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143098058351431975469362235939043469145970868954495 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G021082F04AtanDown ^ 2)) * q11EdgeS004G021082F04AtanH4)) = q11EdgeS004G021082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G021082F04AtanDown ^ 2) 3 2 q11EdgeS004G021082F04AtanH4 q11EdgeS004G021082F04AtanH3 q11EdgeS004G021082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_76459842f85c4b52 : q11EdgeS004G021082F04AtanH2 = N3.frac (1212054519216446816317618858389895267904934208947472043198139363299062568293) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G021082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082F04AtanH2_exact : hsum (-q11EdgeS004G021082F04AtanDown ^ 2) 2 4 = q11EdgeS004G021082F04AtanH2 := by
  have hBridge1 : q11EdgeS004G021082F04AtanDown = N3.frac (131489688271) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (131489688271 : Int) * (131489688271 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17289538121604754969441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G021082F04AtanDown * q11EdgeS004G021082F04AtanDown) = N3.frac (17289538121604754969441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082F04AtanDown ^ 2) = (q11EdgeS004G021082F04AtanDown * q11EdgeS004G021082F04AtanDown) := pow_two q11EdgeS004G021082F04AtanDown
  have hBridge8 : (q11EdgeS004G021082F04AtanDown ^ 2) = N3.frac (17289538121604754969441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G021082F04AtanDown ^ 2)) = N3.frac (-17289538121604754969441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17289538121604754969441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G021082F04AtanH2 = N3.frac (1212054519216446816317618858389895267904934208947472043198139363299062568293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_76459842f85c4b52
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G021082F04AtanH3 = N3.frac (143098058351431975469362235939043469145970868954495) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0c4a4ebc3da85c3f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-17289538121604754969441 : Int) * (143098058351431975469362235939043469145970868954495 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-2474099334994704816721261924989452712702426317466378956026746839344587295 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G021082F04AtanDown ^ 2)) * q11EdgeS004G021082F04AtanH3) = N3.frac (-2474099334994704816721261924989452712702426317466378956026746839344587295) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-2474099334994704816721261924989452712702426317466378956026746839344587295 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1212054519216446816317618858389895267904934208947472043198139363299062568293 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G021082F04AtanDown ^ 2)) * q11EdgeS004G021082F04AtanH3)) = N3.frac (1212054519216446816317618858389895267904934208947472043198139363299062568293) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1212054519216446816317618858389895267904934208947472043198139363299062568293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1212054519216446816317618858389895267904934208947472043198139363299062568293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G021082F04AtanDown ^ 2)) * q11EdgeS004G021082F04AtanH3)) = q11EdgeS004G021082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G021082F04AtanDown ^ 2) 2 3 q11EdgeS004G021082F04AtanH3 q11EdgeS004G021082F04AtanH2 q11EdgeS004G021082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_50337f0a2391e997 : q11EdgeS004G021082F04AtanH1 = N3.frac (2446109163673195064891627946288085334117628389093134613115751923792375480076013862098636230221211067) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G021082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082F04AtanH1_exact : hsum (-q11EdgeS004G021082F04AtanDown ^ 2) 1 5 = q11EdgeS004G021082F04AtanH1 := by
  have hBridge1 : q11EdgeS004G021082F04AtanDown = N3.frac (131489688271) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (131489688271 : Int) * (131489688271 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17289538121604754969441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G021082F04AtanDown * q11EdgeS004G021082F04AtanDown) = N3.frac (17289538121604754969441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082F04AtanDown ^ 2) = (q11EdgeS004G021082F04AtanDown * q11EdgeS004G021082F04AtanDown) := pow_two q11EdgeS004G021082F04AtanDown
  have hBridge8 : (q11EdgeS004G021082F04AtanDown ^ 2) = N3.frac (17289538121604754969441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G021082F04AtanDown ^ 2)) = N3.frac (-17289538121604754969441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17289538121604754969441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G021082F04AtanH1 = N3.frac (2446109163673195064891627946288085334117628389093134613115751923792375480076013862098636230221211067) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_50337f0a2391e997
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G021082F04AtanH2 = N3.frac (1212054519216446816317618858389895267904934208947472043198139363299062568293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_76459842f85c4b52
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-17289538121604754969441 : Int) * (1212054519216446816317618858389895267904934208947472043198139363299062568293 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-20955862815456080274622124337747358248495334228799336173081133242288303200625973177884980190534213 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G021082F04AtanDown ^ 2)) * q11EdgeS004G021082F04AtanH2) = N3.frac (-20955862815456080274622124337747358248495334228799336173081133242288303200625973177884980190534213) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-20955862815456080274622124337747358248495334228799336173081133242288303200625973177884980190534213 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2446109163673195064891627946288085334117628389093134613115751923792375480076013862098636230221211067 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G021082F04AtanDown ^ 2)) * q11EdgeS004G021082F04AtanH2)) = N3.frac (2446109163673195064891627946288085334117628389093134613115751923792375480076013862098636230221211067) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2446109163673195064891627946288085334117628389093134613115751923792375480076013862098636230221211067 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2446109163673195064891627946288085334117628389093134613115751923792375480076013862098636230221211067 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G021082F04AtanDown ^ 2)) * q11EdgeS004G021082F04AtanH2)) = q11EdgeS004G021082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G021082F04AtanDown ^ 2) 1 4 q11EdgeS004G021082F04AtanH2 q11EdgeS004G021082F04AtanH1 q11EdgeS004G021082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_4116b3792b2b4bef : q11EdgeS004G021082F04AtanH0 = N3.frac (8905203729936203832024920527730559984249468621586305193814239878260698931623966026750960173483625671778185701839076468544293) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G021082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082F04AtanH0_exact : hsum (-q11EdgeS004G021082F04AtanDown ^ 2) 0 6 = q11EdgeS004G021082F04AtanH0 := by
  have hBridge1 : q11EdgeS004G021082F04AtanDown = N3.frac (131489688271) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (131489688271 : Int) * (131489688271 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17289538121604754969441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G021082F04AtanDown * q11EdgeS004G021082F04AtanDown) = N3.frac (17289538121604754969441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082F04AtanDown ^ 2) = (q11EdgeS004G021082F04AtanDown * q11EdgeS004G021082F04AtanDown) := pow_two q11EdgeS004G021082F04AtanDown
  have hBridge8 : (q11EdgeS004G021082F04AtanDown ^ 2) = N3.frac (17289538121604754969441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G021082F04AtanDown ^ 2)) = N3.frac (-17289538121604754969441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17289538121604754969441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G021082F04AtanH0 = N3.frac (8905203729936203832024920527730559984249468621586305193814239878260698931623966026750960173483625671778185701839076468544293) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4116b3792b2b4bef
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G021082F04AtanH1 = N3.frac (2446109163673195064891627946288085334117628389093134613115751923792375480076013862098636230221211067) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_50337f0a2391e997
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-17289538121604754969441 : Int) * (2446109163673195064891627946288085334117628389093134613115751923792375480076013862098636230221211067 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-42292097634934431132839403259876160302961950566954278143994792152645078664388712640760975632051914147218789046493596003547 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G021082F04AtanDown ^ 2)) * q11EdgeS004G021082F04AtanH1) = N3.frac (-42292097634934431132839403259876160302961950566954278143994792152645078664388712640760975632051914147218789046493596003547) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-42292097634934431132839403259876160302961950566954278143994792152645078664388712640760975632051914147218789046493596003547 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8905203729936203832024920527730559984249468621586305193814239878260698931623966026750960173483625671778185701839076468544293 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G021082F04AtanDown ^ 2)) * q11EdgeS004G021082F04AtanH1)) = N3.frac (8905203729936203832024920527730559984249468621586305193814239878260698931623966026750960173483625671778185701839076468544293) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8905203729936203832024920527730559984249468621586305193814239878260698931623966026750960173483625671778185701839076468544293 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8905203729936203832024920527730559984249468621586305193814239878260698931623966026750960173483625671778185701839076468544293 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G021082F04AtanDown ^ 2)) * q11EdgeS004G021082F04AtanH1)) = q11EdgeS004G021082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G021082F04AtanDown ^ 2) 0 5 q11EdgeS004G021082F04AtanH1 q11EdgeS004G021082F04AtanH0 q11EdgeS004G021082F04AtanH1_exact hBridge33
theorem q11EdgeS004G021082F04AtanP0_exact : (q11EdgeS004G021082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G021082F04AtanP0 := by
  have hBridge1 : q11EdgeS004G021082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G021082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d6ce8ed0a9185ca6 : q11EdgeS004G021082F04AtanP1 = N3.frac (17289538121604754969441) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G021082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082F04AtanP1_exact : (q11EdgeS004G021082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G021082F04AtanP1 := by
  have hBridge1 : q11EdgeS004G021082F04AtanP1 = N3.frac (17289538121604754969441) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d6ce8ed0a9185ca6
  have hBridge2 : q11EdgeS004G021082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G021082F04AtanDown = N3.frac (131489688271) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (131489688271 : Int) * (131489688271 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17289538121604754969441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G021082F04AtanDown * q11EdgeS004G021082F04AtanDown) = N3.frac (17289538121604754969441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082F04AtanDown ^ 2) = (q11EdgeS004G021082F04AtanDown * q11EdgeS004G021082F04AtanDown) := pow_two q11EdgeS004G021082F04AtanDown
  have hBridge10 : (q11EdgeS004G021082F04AtanDown ^ 2) = N3.frac (17289538121604754969441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (17289538121604754969441 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17289538121604754969441 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G021082F04AtanP0 * (q11EdgeS004G021082F04AtanDown ^ 2)) = N3.frac (17289538121604754969441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17289538121604754969441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (17289538121604754969441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G021082F04AtanP0 * (q11EdgeS004G021082F04AtanDown ^ 2)) = q11EdgeS004G021082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082F04AtanDown ^ 2) 0 q11EdgeS004G021082F04AtanP0 q11EdgeS004G021082F04AtanP1 q11EdgeS004G021082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_0d8ddafafbc4f402 : q11EdgeS004G021082F04AtanP2 = N3.frac (298928128458424078837394447693785584843852481) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G021082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082F04AtanP2_exact : (q11EdgeS004G021082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G021082F04AtanP2 := by
  have hBridge1 : q11EdgeS004G021082F04AtanP2 = N3.frac (298928128458424078837394447693785584843852481) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0d8ddafafbc4f402
  have hBridge2 : q11EdgeS004G021082F04AtanP1 = N3.frac (17289538121604754969441) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d6ce8ed0a9185ca6
  have hBridge3 : q11EdgeS004G021082F04AtanDown = N3.frac (131489688271) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (131489688271 : Int) * (131489688271 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17289538121604754969441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G021082F04AtanDown * q11EdgeS004G021082F04AtanDown) = N3.frac (17289538121604754969441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082F04AtanDown ^ 2) = (q11EdgeS004G021082F04AtanDown * q11EdgeS004G021082F04AtanDown) := pow_two q11EdgeS004G021082F04AtanDown
  have hBridge10 : (q11EdgeS004G021082F04AtanDown ^ 2) = N3.frac (17289538121604754969441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17289538121604754969441 : Int) * (17289538121604754969441 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (298928128458424078837394447693785584843852481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G021082F04AtanP1 * (q11EdgeS004G021082F04AtanDown ^ 2)) = N3.frac (298928128458424078837394447693785584843852481) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (298928128458424078837394447693785584843852481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (298928128458424078837394447693785584843852481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G021082F04AtanP1 * (q11EdgeS004G021082F04AtanDown ^ 2)) = q11EdgeS004G021082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082F04AtanDown ^ 2) 1 q11EdgeS004G021082F04AtanP1 q11EdgeS004G021082F04AtanP2 q11EdgeS004G021082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_40a04ca20f3966b9 : q11EdgeS004G021082F04AtanP3 = N3.frac (5168329272601886345834370239951773457981185677037778520903867033121) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G021082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082F04AtanP3_exact : (q11EdgeS004G021082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G021082F04AtanP3 := by
  have hBridge1 : q11EdgeS004G021082F04AtanP3 = N3.frac (5168329272601886345834370239951773457981185677037778520903867033121) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_40a04ca20f3966b9
  have hBridge2 : q11EdgeS004G021082F04AtanP2 = N3.frac (298928128458424078837394447693785584843852481) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0d8ddafafbc4f402
  have hBridge3 : q11EdgeS004G021082F04AtanDown = N3.frac (131489688271) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (131489688271 : Int) * (131489688271 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17289538121604754969441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G021082F04AtanDown * q11EdgeS004G021082F04AtanDown) = N3.frac (17289538121604754969441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082F04AtanDown ^ 2) = (q11EdgeS004G021082F04AtanDown * q11EdgeS004G021082F04AtanDown) := pow_two q11EdgeS004G021082F04AtanDown
  have hBridge10 : (q11EdgeS004G021082F04AtanDown ^ 2) = N3.frac (17289538121604754969441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (298928128458424078837394447693785584843852481 : Int) * (17289538121604754969441 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (5168329272601886345834370239951773457981185677037778520903867033121 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G021082F04AtanP2 * (q11EdgeS004G021082F04AtanDown ^ 2)) = N3.frac (5168329272601886345834370239951773457981185677037778520903867033121) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5168329272601886345834370239951773457981185677037778520903867033121 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (5168329272601886345834370239951773457981185677037778520903867033121 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G021082F04AtanP2 * (q11EdgeS004G021082F04AtanDown ^ 2)) = q11EdgeS004G021082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082F04AtanDown ^ 2) 2 q11EdgeS004G021082F04AtanP2 q11EdgeS004G021082F04AtanP3 q11EdgeS004G021082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ad0bafa2a2062231 : q11EdgeS004G021082F04AtanP4 = N3.frac (89358025983656087644126113351308124135431216058819032935992333090272443392954817689855361) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G021082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082F04AtanP4_exact : (q11EdgeS004G021082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G021082F04AtanP4 := by
  have hBridge1 : q11EdgeS004G021082F04AtanP4 = N3.frac (89358025983656087644126113351308124135431216058819032935992333090272443392954817689855361) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ad0bafa2a2062231
  have hBridge2 : q11EdgeS004G021082F04AtanP3 = N3.frac (5168329272601886345834370239951773457981185677037778520903867033121) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_40a04ca20f3966b9
  have hBridge3 : q11EdgeS004G021082F04AtanDown = N3.frac (131489688271) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (131489688271 : Int) * (131489688271 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17289538121604754969441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G021082F04AtanDown * q11EdgeS004G021082F04AtanDown) = N3.frac (17289538121604754969441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082F04AtanDown ^ 2) = (q11EdgeS004G021082F04AtanDown * q11EdgeS004G021082F04AtanDown) := pow_two q11EdgeS004G021082F04AtanDown
  have hBridge10 : (q11EdgeS004G021082F04AtanDown ^ 2) = N3.frac (17289538121604754969441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5168329272601886345834370239951773457981185677037778520903867033121 : Int) * (17289538121604754969441 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (89358025983656087644126113351308124135431216058819032935992333090272443392954817689855361 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G021082F04AtanP3 * (q11EdgeS004G021082F04AtanDown ^ 2)) = N3.frac (89358025983656087644126113351308124135431216058819032935992333090272443392954817689855361) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (89358025983656087644126113351308124135431216058819032935992333090272443392954817689855361 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (89358025983656087644126113351308124135431216058819032935992333090272443392954817689855361 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G021082F04AtanP3 * (q11EdgeS004G021082F04AtanDown ^ 2)) = q11EdgeS004G021082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082F04AtanDown ^ 2) 3 q11EdgeS004G021082F04AtanP3 q11EdgeS004G021082F04AtanP4 q11EdgeS004G021082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_892d00c7e46ae78c : q11EdgeS004G021082F04AtanP5 = N3.frac (1544958996715770160549889539767685982819458623531236787800202568649750360225324907877830212112438886057265023201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G021082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082F04AtanP5_exact : (q11EdgeS004G021082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G021082F04AtanP5 := by
  have hBridge1 : q11EdgeS004G021082F04AtanP5 = N3.frac (1544958996715770160549889539767685982819458623531236787800202568649750360225324907877830212112438886057265023201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_892d00c7e46ae78c
  have hBridge2 : q11EdgeS004G021082F04AtanP4 = N3.frac (89358025983656087644126113351308124135431216058819032935992333090272443392954817689855361) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ad0bafa2a2062231
  have hBridge3 : q11EdgeS004G021082F04AtanDown = N3.frac (131489688271) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (131489688271 : Int) * (131489688271 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17289538121604754969441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G021082F04AtanDown * q11EdgeS004G021082F04AtanDown) = N3.frac (17289538121604754969441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082F04AtanDown ^ 2) = (q11EdgeS004G021082F04AtanDown * q11EdgeS004G021082F04AtanDown) := pow_two q11EdgeS004G021082F04AtanDown
  have hBridge10 : (q11EdgeS004G021082F04AtanDown ^ 2) = N3.frac (17289538121604754969441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (89358025983656087644126113351308124135431216058819032935992333090272443392954817689855361 : Int) * (17289538121604754969441 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1544958996715770160549889539767685982819458623531236787800202568649750360225324907877830212112438886057265023201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G021082F04AtanP4 * (q11EdgeS004G021082F04AtanDown ^ 2)) = N3.frac (1544958996715770160549889539767685982819458623531236787800202568649750360225324907877830212112438886057265023201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1544958996715770160549889539767685982819458623531236787800202568649750360225324907877830212112438886057265023201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1544958996715770160549889539767685982819458623531236787800202568649750360225324907877830212112438886057265023201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G021082F04AtanP4 * (q11EdgeS004G021082F04AtanDown ^ 2)) = q11EdgeS004G021082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082F04AtanDown ^ 2) 4 q11EdgeS004G021082F04AtanP4 q11EdgeS004G021082F04AtanP5 q11EdgeS004G021082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_7d53131eb4ebb605 : q11EdgeS004G021082F04AtanP6 = N3.frac (26711627470033543623548049122958680396292513422904771827842987069307024856266626628094903769621481408857303534227180335402958911000641) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G021082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082F04AtanP6_exact : (q11EdgeS004G021082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G021082F04AtanP6 := by
  have hBridge1 : q11EdgeS004G021082F04AtanP6 = N3.frac (26711627470033543623548049122958680396292513422904771827842987069307024856266626628094903769621481408857303534227180335402958911000641) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_7d53131eb4ebb605
  have hBridge2 : q11EdgeS004G021082F04AtanP5 = N3.frac (1544958996715770160549889539767685982819458623531236787800202568649750360225324907877830212112438886057265023201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_892d00c7e46ae78c
  have hBridge3 : q11EdgeS004G021082F04AtanDown = N3.frac (131489688271) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (131489688271 : Int) * (131489688271 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17289538121604754969441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G021082F04AtanDown * q11EdgeS004G021082F04AtanDown) = N3.frac (17289538121604754969441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082F04AtanDown ^ 2) = (q11EdgeS004G021082F04AtanDown * q11EdgeS004G021082F04AtanDown) := pow_two q11EdgeS004G021082F04AtanDown
  have hBridge10 : (q11EdgeS004G021082F04AtanDown ^ 2) = N3.frac (17289538121604754969441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1544958996715770160549889539767685982819458623531236787800202568649750360225324907877830212112438886057265023201 : Int) * (17289538121604754969441 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (26711627470033543623548049122958680396292513422904771827842987069307024856266626628094903769621481408857303534227180335402958911000641 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G021082F04AtanP5 * (q11EdgeS004G021082F04AtanDown ^ 2)) = N3.frac (26711627470033543623548049122958680396292513422904771827842987069307024856266626628094903769621481408857303534227180335402958911000641) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (26711627470033543623548049122958680396292513422904771827842987069307024856266626628094903769621481408857303534227180335402958911000641 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (26711627470033543623548049122958680396292513422904771827842987069307024856266626628094903769621481408857303534227180335402958911000641 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G021082F04AtanP5 * (q11EdgeS004G021082F04AtanDown ^ 2)) = q11EdgeS004G021082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082F04AtanDown ^ 2) 5 q11EdgeS004G021082F04AtanP5 q11EdgeS004G021082F04AtanP6 q11EdgeS004G021082F04AtanP5_exact hBridge19
def q11EdgeS004G021082F04AtanSeries : QI := ⟨((18402573489622062778620915516354927551505286552817800986373461648597848029603442976976435001577156174570948177057865065925088336462527912261294875440074914083449 : Rat) / (45045 * 2 ^ 520)), ((18402573489787022205804772718359180121107704189673484197555179477346301653578939132424034108836664763942033083632262440405909606342751599831951392961851044318599 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G021082F04AtanShifted : QI := ⟨((18402573489622062778620915516354927551505286552817800986373461648597848029603442976976435001577156174570948177057865065925088336462527912261294875440074914083449 : Rat) / (45045 * 2 ^ 520)), ((18402573489787022205804772718359180121107704189673484197555179477346301653578939132424034108836664763942033083632262440405909606342751599831951392961851044318599 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G021082F04AtanPositive : QI := ⟨((4281273361832331048634120613116582878162854485194041328927654513023078163091370355003989826074922676673563066698894226509801778639913345659333058454525573585193432463274905557 : Rat) / (859165191650390625 * 2 ^ 520)), ((4281273361835477400027952232922981476950750010946914494150994969251064338712230076602522142072997725721810149487521573036008787969648087360389766168518535865209253782109843499 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS004G021082F04AtanValue : QI := ⟨((798120324881 : Rat) / 549755813888), ((399060162441 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_730c4b877ad63432 : q11EdgeS004G021082F04AtanSeries.lo = N3.frac (18402573489622062778620915516354927551505286552817800986373461648597848029603442976976435001577156174570948177057865065925088336462527912261294875440074914083449) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G021082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_eb3e6da0823dbab2 : q11EdgeS004G021082F04AtanSeries.hi = N3.frac (18402573489787022205804772718359180121107704189673484197555179477346301653578939132424034108836664763942033083632262440405909606342751599831951392961851044318599) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G021082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082F04AtanSeries_exact : atser q11EdgeS004G021082F04AtanRatio = q11EdgeS004G021082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G021082F04AtanRatio q11EdgeS004G021082F04AtanDown q11EdgeS004G021082F04AtanUp q11EdgeS004G021082F04AtanH0 q11EdgeS004G021082F04AtanP6 q11EdgeS004G021082F04AtanSeries
    q11EdgeS004G021082F04AtanDown_exact q11EdgeS004G021082F04AtanUp_exact q11EdgeS004G021082F04AtanH0_exact q11EdgeS004G021082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G021082F04AtanDown = N3.frac (131489688271) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G021082F04AtanUp = N3.frac (8218105517) (68719476736) := rfl
  have hBridge6 : q11EdgeS004G021082F04AtanH0 = N3.frac (8905203729936203832024920527730559984249468621586305193814239878260698931623966026750960173483625671778185701839076468544293) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4116b3792b2b4bef
  have hBridge7 : q11EdgeS004G021082F04AtanP6 = N3.frac (26711627470033543623548049122958680396292513422904771827842987069307024856266626628094903769621481408857303534227180335402958911000641) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_7d53131eb4ebb605
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (131489688271 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 131489688271 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G021082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (131489688271 : Int) * (8905203729936203832024920527730559984249468621586305193814239878260698931623966026750960173483625671778185701839076468544293 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (1170942462439057912590072446894840143409229298949779331457302639073316292189818036650178200161298019704966600192769516255420623726087403 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G021082F04AtanDown * q11EdgeS004G021082F04AtanH0) = N3.frac (1170942462439057912590072446894840143409229298949779331457302639073316292189818036650178200161298019704966600192769516255420623726087403) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (131489688271 : Int) * (26711627470033543623548049122958680396292513422904771827842987069307024856266626628094903769621481408857303534227180335402958911000641 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (3512303569245791044973812754168031834522021334108831638961457248076664570340947316188946747271271390115868740037158521197436292378495917771181711 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G021082F04AtanDown * q11EdgeS004G021082F04AtanP6) = N3.frac (3512303569245791044973812754168031834522021334108831638961457248076664570340947316188946747271271390115868740037158521197436292378495917771181711) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (3512303569245791044973812754168031834522021334108831638961457248076664570340947316188946747271271390115868740037158521197436292378495917771181711 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (3512303569245791044973812754168031834522021334108831638961457248076664570340947316188946747271271390115868740037158521197436292378495917771181711 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G021082F04AtanDown * q11EdgeS004G021082F04AtanP6) / (13 : Rat)) = N3.frac (3512303569245791044973812754168031834522021334108831638961457248076664570340947316188946747271271390115868740037158521197436292378495917771181711) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((1170942462439057912590072446894840143409229298949779331457302639073316292189818036650178200161298019704966600192769516255420623726087403 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (3512303569245791044973812754168031834522021334108831638961457248076664570340947316188946747271271390115868740037158521197436292378495917771181711 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (18402573489622062778620915516354927551505286552817800986373461648597848029603442976976435001577156174570948177057865065925088336462527912261294875440074914083449 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G021082F04AtanDown * q11EdgeS004G021082F04AtanH0) - ((q11EdgeS004G021082F04AtanDown * q11EdgeS004G021082F04AtanP6) / (13 : Rat))) = N3.frac (18402573489622062778620915516354927551505286552817800986373461648597848029603442976976435001577156174570948177057865065925088336462527912261294875440074914083449) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((1170942462439057912590072446894840143409229298949779331457302639073316292189818036650178200161298019704966600192769516255420623726087403 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (3512303569245791044973812754168031834522021334108831638961457248076664570340947316188946747271271390115868740037158521197436292378495917771181711 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (18402573489646403042355788848296596073891671013431038594218835851855850928332614262448897766478345575529538087791368036293545845014426145767477852150229203340679 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G021082F04AtanDown * q11EdgeS004G021082F04AtanH0) + ((q11EdgeS004G021082F04AtanDown * q11EdgeS004G021082F04AtanP6) / (13 : Rat))) = N3.frac (18402573489646403042355788848296596073891671013431038594218835851855850928332614262448897766478345575529538087791368036293545845014426145767477852150229203340679) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((8218105517 : Int) * 1099511627776 - (131489688271 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G021082F04AtanUp - q11EdgeS004G021082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((18402573489646403042355788848296596073891671013431038594218835851855850928332614262448897766478345575529538087791368036293545845014426145767477852150229203340679 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (18402573489787022205804772718359180121107704189673484197555179477346301653578939132424034108836664763942033083632262440405909606342751599831951392961851044318599 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G021082F04AtanDown * q11EdgeS004G021082F04AtanH0) + ((q11EdgeS004G021082F04AtanDown * q11EdgeS004G021082F04AtanP6) / (13 : Rat))) + (q11EdgeS004G021082F04AtanUp - q11EdgeS004G021082F04AtanDown)) = N3.frac (18402573489787022205804772718359180121107704189673484197555179477346301653578939132424034108836664763942033083632262440405909606342751599831951392961851044318599) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G021082F04AtanSeries.lo = N3.frac (18402573489622062778620915516354927551505286552817800986373461648597848029603442976976435001577156174570948177057865065925088336462527912261294875440074914083449) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_730c4b877ad63432
  have hBridge52 : q11EdgeS004G021082F04AtanSeries.hi = N3.frac (18402573489787022205804772718359180121107704189673484197555179477346301653578939132424034108836664763942033083632262440405909606342751599831951392961851044318599) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eb3e6da0823dbab2
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (18402573489622062778620915516354927551505286552817800986373461648597848029603442976976435001577156174570948177057865065925088336462527912261294875440074914083449 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (18402573489622062778620915516354927551505286552817800986373461648597848029603442976976435001577156174570948177057865065925088336462527912261294875440074914083449 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G021082F04AtanDown * q11EdgeS004G021082F04AtanH0) - ((q11EdgeS004G021082F04AtanDown * q11EdgeS004G021082F04AtanP6) / (13 : Rat))) = q11EdgeS004G021082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (18402573489787022205804772718359180121107704189673484197555179477346301653578939132424034108836664763942033083632262440405909606342751599831951392961851044318599 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (18402573489787022205804772718359180121107704189673484197555179477346301653578939132424034108836664763942033083632262440405909606342751599831951392961851044318599 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G021082F04AtanDown * q11EdgeS004G021082F04AtanH0) + ((q11EdgeS004G021082F04AtanDown * q11EdgeS004G021082F04AtanP6) / (13 : Rat))) + (q11EdgeS004G021082F04AtanUp - q11EdgeS004G021082F04AtanDown)) = q11EdgeS004G021082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_c6377e0ca8f3f2f6 : q11EdgeS004G021082F04AtanShifted.lo = N3.frac (18402573489622062778620915516354927551505286552817800986373461648597848029603442976976435001577156174570948177057865065925088336462527912261294875440074914083449) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G021082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3d8564421c2e8253 : q11EdgeS004G021082F04AtanShifted.hi = N3.frac (18402573489787022205804772718359180121107704189673484197555179477346301653578939132424034108836664763942033083632262440405909606342751599831951392961851044318599) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G021082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082F04AtanShifted_exact : atanS q11EdgeS004G021082F04AtanReduced = q11EdgeS004G021082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G021082F04AtanReduced q11EdgeS004G021082F04AtanRatio q11EdgeS004G021082F04AtanIndex q11EdgeS004G021082F04AtanSeries q11EdgeS004G021082F04AtanShifted
    q11EdgeS004G021082F04AtanIndex_exact q11EdgeS004G021082F04AtanRatio_exact q11EdgeS004G021082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G021082F04AtanSeries.lo = N3.frac (18402573489622062778620915516354927551505286552817800986373461648597848029603442976976435001577156174570948177057865065925088336462527912261294875440074914083449) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_730c4b877ad63432
  have hBridge5 : q11EdgeS004G021082F04AtanSeries.hi = N3.frac (18402573489787022205804772718359180121107704189673484197555179477346301653578939132424034108836664763942033083632262440405909606342751599831951392961851044318599) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eb3e6da0823dbab2
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (18402573489622062778620915516354927551505286552817800986373461648597848029603442976976435001577156174570948177057865065925088336462527912261294875440074914083449 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (18402573489622062778620915516354927551505286552817800986373461648597848029603442976976435001577156174570948177057865065925088336462527912261294875440074914083449 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS004G021082F04AtanSeries.lo) = N3.frac (18402573489622062778620915516354927551505286552817800986373461648597848029603442976976435001577156174570948177057865065925088336462527912261294875440074914083449) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (18402573489787022205804772718359180121107704189673484197555179477346301653578939132424034108836664763942033083632262440405909606342751599831951392961851044318599 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (18402573489787022205804772718359180121107704189673484197555179477346301653578939132424034108836664763942033083632262440405909606342751599831951392961851044318599 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS004G021082F04AtanSeries.hi) = N3.frac (18402573489787022205804772718359180121107704189673484197555179477346301653578939132424034108836664763942033083632262440405909606342751599831951392961851044318599) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS004G021082F04AtanShifted.lo = N3.frac (18402573489622062778620915516354927551505286552817800986373461648597848029603442976976435001577156174570948177057865065925088336462527912261294875440074914083449) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c6377e0ca8f3f2f6
  have hBridge17 : q11EdgeS004G021082F04AtanShifted.hi = N3.frac (18402573489787022205804772718359180121107704189673484197555179477346301653578939132424034108836664763942033083632262440405909606342751599831951392961851044318599) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3d8564421c2e8253
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (18402573489622062778620915516354927551505286552817800986373461648597848029603442976976435001577156174570948177057865065925088336462527912261294875440074914083449 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (18402573489622062778620915516354927551505286552817800986373461648597848029603442976976435001577156174570948177057865065925088336462527912261294875440074914083449 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS004G021082F04AtanSeries.lo) = q11EdgeS004G021082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (18402573489787022205804772718359180121107704189673484197555179477346301653578939132424034108836664763942033083632262440405909606342751599831951392961851044318599 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (18402573489787022205804772718359180121107704189673484197555179477346301653578939132424034108836664763942033083632262440405909606342751599831951392961851044318599 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS004G021082F04AtanSeries.hi) = q11EdgeS004G021082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS004G021082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_e92dbe883dd4de67 : q11EdgeS004G021082F04AtanPositive.lo = N3.frac (4281273361832331048634120613116582878162854485194041328927654513023078163091370355003989826074922676673563066698894226509801778639913345659333058454525573585193432463274905557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G021082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ca8c3148ba33f69a : q11EdgeS004G021082F04AtanPositive.hi = N3.frac (4281273361835477400027952232922981476950750010946914494150994969251064338712230076602522142072997725721810149487521573036008787969648087360389766168518535865209253782109843499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G021082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082F04AtanPositive_exact : atanP q11EdgeS004G021082F04AtanMagnitude = q11EdgeS004G021082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G021082F04AtanMagnitude q11EdgeS004G021082F04AtanReduced q11EdgeS004G021082F04AtanShifted q11EdgeS004G021082F04AtanPositive
    q11EdgeS004G021082F04AtanReduced_exact q11EdgeS004G021082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G021082F04AtanMagnitude = N3.frac (9487172641053044374789) (1134563147525000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1134563147525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1134563147524999999999 rfl
  have hInt7 : (1 : Int) * 1134563147525000000000 < (9487172641053044374789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8352609493528044374788 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G021082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G021082F04AtanShifted.lo = N3.frac (18402573489622062778620915516354927551505286552817800986373461648597848029603442976976435001577156174570948177057865065925088336462527912261294875440074914083449) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c6377e0ca8f3f2f6
  have hBridge24 : q11EdgeS004G021082F04AtanShifted.hi = N3.frac (18402573489787022205804772718359180121107704189673484197555179477346301653578939132424034108836664763942033083632262440405909606342751599831951392961851044318599) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3d8564421c2e8253
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (18402573489787022205804772718359180121107704189673484197555179477346301653578939132424034108836664763942033083632262440405909606342751599831951392961851044318599 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4281273361832331048634120613116582878162854485194041328927654513023078163091370355003989826074922676673563066698894226509801778639913345659333058454525573585193432463274905557 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G021082F04AtanShifted.hi) = N3.frac (4281273361832331048634120613116582878162854485194041328927654513023078163091370355003989826074922676673563066698894226509801778639913345659333058454525573585193432463274905557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (18402573489622062778620915516354927551505286552817800986373461648597848029603442976976435001577156174570948177057865065925088336462527912261294875440074914083449 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4281273361835477400027952232922981476950750010946914494150994969251064338712230076602522142072997725721810149487521573036008787969648087360389766168518535865209253782109843499 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G021082F04AtanShifted.lo) = N3.frac (4281273361835477400027952232922981476950750010946914494150994969251064338712230076602522142072997725721810149487521573036008787969648087360389766168518535865209253782109843499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G021082F04AtanPositive.lo = N3.frac (4281273361832331048634120613116582878162854485194041328927654513023078163091370355003989826074922676673563066698894226509801778639913345659333058454525573585193432463274905557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e92dbe883dd4de67
  have hBridge46 : q11EdgeS004G021082F04AtanPositive.hi = N3.frac (4281273361835477400027952232922981476950750010946914494150994969251064338712230076602522142072997725721810149487521573036008787969648087360389766168518535865209253782109843499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ca8c3148ba33f69a
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4281273361832331048634120613116582878162854485194041328927654513023078163091370355003989826074922676673563066698894226509801778639913345659333058454525573585193432463274905557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4281273361832331048634120613116582878162854485194041328927654513023078163091370355003989826074922676673563066698894226509801778639913345659333058454525573585193432463274905557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G021082F04AtanShifted.hi) = q11EdgeS004G021082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4281273361835477400027952232922981476950750010946914494150994969251064338712230076602522142072997725721810149487521573036008787969648087360389766168518535865209253782109843499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4281273361835477400027952232922981476950750010946914494150994969251064338712230076602522142072997725721810149487521573036008787969648087360389766168518535865209253782109843499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G021082F04AtanShifted.lo) = q11EdgeS004G021082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G021082F04AtanValue_exact : atanI q11EdgeS004G021082F04AtanArgument = q11EdgeS004G021082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G021082F04AtanArgument q11EdgeS004G021082F04AtanMagnitude q11EdgeS004G021082F04AtanPositive q11EdgeS004G021082F04AtanValue
    q11EdgeS004G021082F04AtanMagnitude_exact q11EdgeS004G021082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G021082F04AtanArgument = N3.frac (9487172641053044374789) (1134563147525000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1134563147525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1134563147524999999999 rfl
  have hInt7 : (0 : Int) * 1134563147525000000000 ≤ (9487172641053044374789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9487172641053044374789 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G021082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G021082F04AtanPositive.lo = N3.frac (4281273361832331048634120613116582878162854485194041328927654513023078163091370355003989826074922676673563066698894226509801778639913345659333058454525573585193432463274905557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e92dbe883dd4de67
  have hBridge10 : q11EdgeS004G021082F04AtanPositive.hi = N3.frac (4281273361835477400027952232922981476950750010946914494150994969251064338712230076602522142072997725721810149487521573036008787969648087360389766168518535865209253782109843499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ca8c3148ba33f69a
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1596240649762 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4281273361832331048634120613116582878162854485194041328927654513023078163091370355003989826074922676673563066698894226509801778639913345659333058454525573585193432463274905557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 839372405935569226646756487009585747378102471719362786945661831647868388107659364288798971975583552894934867689277608214872799135007170362806834369122678720112748749737951232 rfl
  have hInt13 : (4281273361832331048634120613116582878162854485194041328927654513023078163091370355003989826074922676673563066698894226509801778639913345659333058454525573585193432463274905557 : Int) * 1099511627776 < ((1596240649762 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2109625192718064984048126110862398328853870347560834281899835361869938549073311942205539054200823502282298946041241259757331027287180980238936836136146159679887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS004G021082F04AtanPositive.lo) = N3.frac (1596240649762) 1099511627776 := root129_rdn_cert (1596240649762 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1596240649764 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4281273361835477400027952232922981476950750010946914494150994969251064338712230076602522142072997725721810149487521573036008787969648087360389766168518535865209253782109843499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1349824749869025754943959222702151757115031456023625333567721561446541366283139593377164207448366054084788173656246611520133538740586897656920972972217853625878453218101428223 rfl
  have hInt17 : (4281273361835477400027952232922981476950750010946914494150994969251064338712230076602522142072997725721810149487521573036008787969648087360389766168518535865209253782109843499 : Int) * 1099511627776 ≤ (1596240649764 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1599172848784608455750923375169832319116941363256571735277775632071265570897831713117173818728041001092445640074272256452070287681601252944822697533050984774121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS004G021082F04AtanPositive.hi) = N3.frac (1596240649764) 1099511627776 := root129_rup_cert (1596240649764 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G021082F04AtanValue.lo = N3.frac (798120324881) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G021082F04AtanValue.hi = N3.frac (399060162441) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1596240649762 : Int) * 549755813888 = (798120324881 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G021082F04AtanPositive.lo) = q11EdgeS004G021082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1596240649764 : Int) * 274877906944 = (399060162441 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G021082F04AtanPositive.hi) = q11EdgeS004G021082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G021082F04 : EV := ⟨⟨((478517533899 : Rat) / 68719476736), ((1914070137083 : Rat) / 274877906944)⟩, ⟨((1037929860761 : Rat) / 549755813888), ((4151719444857 : Rat) / 2199023255552)⟩, ⟨((798120324881 : Rat) / 549755813888), ((399060162441 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS004G021082F04AtU_exact : edge q11EdgeS004G021082F04U q11EdgeS004G021082Y = q11EdgeS004G021082F04 := by
  refine q11Edge082_exact q11EdgeS004G021082F04U q11EdgeS004G021082Y q11EdgeS004G021082F04LogArgument q11EdgeS004G021082F04AtanArgument q11EdgeS004G021082F04LogValue q11EdgeS004G021082F04AtanValue q11EdgeS004G021082F04
    q11EdgeS004G021082F04LogArgument_exact q11EdgeS004G021082F04AtanArgument_exact q11EdgeS004G021082F04LogValue_exact q11EdgeS004G021082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G021082F04U = N3.frac (9487172641053044374789) (1446370555210134805000) := rfl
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
  have hInt18 : (0 : Int) * 1446370555210134805000 ≤ (9487172641053044374789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9487172641053044374789 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G021082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (289274111042026961 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 289274111042026960 rfl
  have hInt22 : (0 : Int) * 289274111042026961 ≤ (226912629505000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 226912629505000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G021082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G021082F04LogValue.lo = N3.frac (1037929860761) (274877906944) := rfl
  have hBridge25 : q11EdgeS004G021082F04LogValue.hi = N3.frac (4151719444857) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1037929860761 : Int) * (549755813888 : Int) = (1037929860761 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082F04LogValue.lo) = N3.frac (1037929860761) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (4151719444857 : Int) * (2199023255552 : Int) = (4151719444857 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082F04LogValue.hi) = N3.frac (4151719444857) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G021082F04AtanValue.lo = N3.frac (798120324881) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G021082F04AtanValue.hi = N3.frac (399060162441) (274877906944) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1037929860761 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (488174046873 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082F04LogValue.lo) - (1 : Rat)) = N3.frac (488174046873) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1446370555210134805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (795150621763186098588971171840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9487172641053044374789 : Int) * (488174046873 : Int) * (795150621763186098588971171840000 : Int) = (4631391461565672088697594265484797 : Int) * 1446370555210134805000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS004G021082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082F04LogValue.lo) - (1 : Rat))) = N3.frac (4631391461565672088697594265484797) (795150621763186098588971171840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (289274111042026961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2484845693009956558090534912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (226912629505000000 : Int) * (798120324881 : Int) * (2484845693009956558090534912 : Int) = (2829743462189571659592265625 : Int) * 289274111042026961 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G021082Y * q11EdgeS004G021082F04AtanValue.lo) = N3.frac (2829743462189571659592265625) (2484845693009956558090534912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (795150621763186098588971171840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2484845693009956558090534912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (795150621763186098588971171840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((4631391461565672088697594265484797 : Int) * 2484845693009956558090534912 + (2829743462189571659592265625 : Int) * 795150621763186098588971171840000) * (795150621763186098588971171840000 : Int) = (5536909369466335019767119265484797 : Int) * 795150621763186098588971171840000 * 2484845693009956558090534912 := rfl
  have hBridge57 : ((q11EdgeS004G021082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G021082Y * q11EdgeS004G021082F04AtanValue.lo)) = N3.frac (5536909369466335019767119265484797) (795150621763186098588971171840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((4151719444857 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1952696189305 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082F04LogValue.hi) - (1 : Rat)) = N3.frac (1952696189305) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1446370555210134805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (636120497410548878871176937472000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (9487172641053044374789 : Int) * (1952696189305 : Int) * (636120497410548878871176937472000 : Int) = (3705113172692586470603909302686329 : Int) * 1446370555210134805000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G021082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082F04LogValue.hi) - (1 : Rat))) = N3.frac (3705113172692586470603909302686329) (636120497410548878871176937472000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (289274111042026961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1242422846504978279045267456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (226912629505000000 : Int) * (399060162441 : Int) * (1242422846504978279045267456 : Int) = (1414871731096558584714140625 : Int) * 289274111042026961 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS004G021082Y * q11EdgeS004G021082F04AtanValue.hi) = N3.frac (1414871731096558584714140625) (1242422846504978279045267456) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (636120497410548878871176937472000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1242422846504978279045267456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (636120497410548878871176937472000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((3705113172692586470603909302686329 : Int) * 1242422846504978279045267456 + (1414871731096558584714140625 : Int) * 636120497410548878871176937472000) * (636120497410548878871176937472000 : Int) = (4429527499014024465977549302686329 : Int) * 636120497410548878871176937472000 * 1242422846504978279045267456 := rfl
  have hBridge77 : ((q11EdgeS004G021082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G021082Y * q11EdgeS004G021082F04AtanValue.hi)) = N3.frac (4429527499014024465977549302686329) (636120497410548878871176937472000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (795150621763186098588971171840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7656280542384 : Int) * 795150621763186098588971171840000 ≤ (5536909369466335019767119265484797 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 94512708401339419823375984361472 rfl
  have hInt80 : (5536909369466335019767119265484797 : Int) * 1099511627776 < ((7656280542384 : Int)+1) * 795150621763186098588971171840000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 700637913361846678765595187478527 rfl
  have hBridge81 : (rdn ((q11EdgeS004G021082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G021082Y * q11EdgeS004G021082F04AtanValue.lo))) = N3.frac (7656280542384) 1099511627776 := root129_rdn_cert (7656280542384 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (636120497410548878871176937472000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7656280548332 : Int)-1) * 636120497410548878871176937472000 < (4429527499014024465977549302686329 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 438639692172501728493867372642303 rfl
  have hInt84 : (4429527499014024465977549302686329 : Int) * 1099511627776 ≤ (7656280548332 : Int) * 636120497410548878871176937472000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 197480805238047150377309564829696 rfl
  have hBridge85 : (rup ((q11EdgeS004G021082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G021082Y * q11EdgeS004G021082F04AtanValue.hi))) = N3.frac (7656280548332) 1099511627776 := root129_rup_cert (7656280548332 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G021082F04.g.lo = N3.frac (478517533899) (68719476736) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7656280542384 : Int) * 68719476736 = (478517533899 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G021082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G021082Y * q11EdgeS004G021082F04AtanValue.lo))) = q11EdgeS004G021082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G021082F04.g.hi = N3.frac (1914070137083) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7656280548332 : Int) * 274877906944 = (1914070137083 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G021082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G021082Y * q11EdgeS004G021082F04AtanValue.hi))) = q11EdgeS004G021082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G021082F04.l.lo = N3.frac (1037929860761) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1037929860761 : Int) * 549755813888 = (1037929860761 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082F04LogValue.lo) = q11EdgeS004G021082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G021082F04.l.hi = N3.frac (4151719444857) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (4151719444857 : Int) * 2199023255552 = (4151719444857 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082F04LogValue.hi) = q11EdgeS004G021082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G021082F04.a.lo = N3.frac (798120324881) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (798120324881 : Int) * 549755813888 = (798120324881 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G021082F04AtanValue.lo = q11EdgeS004G021082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G021082F04.a.hi = N3.frac (399060162441) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (399060162441 : Int) * 274877906944 = (399060162441 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS004G021082F04AtanValue.hi = q11EdgeS004G021082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G021082F04_exact : edge (q11EdgeS004G021082X + frequencyEdge 4) q11EdgeS004G021082Y = q11EdgeS004G021082F04 := by
  rw [q11EdgeS004G021082F04U_exact]
  exact q11EdgeS004G021082F04AtU_exact

end Li2Lean.P0.Q11Data
end
