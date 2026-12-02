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
def q11EdgeS004G021082F00U : Rat := ((3701690420212505154789 : Rat) / 1446370555210134805000)
def q11EdgeS004G021082F00LogArgument : Rat := ((14989745502814867905036900283571896849634521 : Rat) / 2091987782978873614109490186272388025000000)
def q11EdgeS004G021082F00AtanArgument : Rat := ((3701690420212505154789 : Rat) / 1134563147525000000000)
theorem q11EdgeS004G021082F00U_exact : q11EdgeS004G021082X + frequencyEdge 0 = q11EdgeS004G021082F00U := by
  have hBridge1 : q11EdgeS004G021082X = N3.frac (2978505142607437752289) (1446370555210134805000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1446370555210134805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1446370555210134805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((2978505142607437752289 : Int) * 2 + (1 : Int) * 1446370555210134805000) * (1446370555210134805000 : Int) = (3701690420212505154789 : Int) * 1446370555210134805000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G021082X + frequencyEdge 0) = N3.frac (3701690420212505154789) (1446370555210134805000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G021082F00U = N3.frac (3701690420212505154789) (1446370555210134805000) := rfl
  have hInt9 : (1446370555210134805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1446370555210134805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3701690420212505154789 : Int) * 1446370555210134805000 = (3701690420212505154789 : Int) * 1446370555210134805000 := rfl
  have hBridge12 : (q11EdgeS004G021082X + frequencyEdge 0) = q11EdgeS004G021082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G021082F00LogArgument_exact : q11EdgeS004G021082F00U ^ 2 + q11EdgeS004G021082Y ^ 2 = q11EdgeS004G021082F00LogArgument := by
  have hBridge1 : q11EdgeS004G021082F00U = N3.frac (3701690420212505154789) (1446370555210134805000) := rfl
  have hInt2 : (1446370555210134805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1446370555210134805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2091987782978873614109490186272388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3701690420212505154789 : Int) * (3701690420212505154789 : Int) * (2091987782978873614109490186272388025000000 : Int) = (13702511967093032991411275283571896849634521 : Int) * 1446370555210134805000 * 1446370555210134805000 := rfl
  have hBridge6 : (q11EdgeS004G021082F00U * q11EdgeS004G021082F00U) = N3.frac (13702511967093032991411275283571896849634521) (2091987782978873614109490186272388025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082F00U ^ 2) = (q11EdgeS004G021082F00U * q11EdgeS004G021082F00U) := pow_two q11EdgeS004G021082F00U
  have hBridge8 : (q11EdgeS004G021082F00U ^ 2) = N3.frac (13702511967093032991411275283571896849634521) (2091987782978873614109490186272388025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((13702511967093032991411275283571896849634521 : Int) * 83679511319154944564379607450895521 + (51489341428873396545025000000000000 : Int) * 2091987782978873614109490186272388025000000) * (2091987782978873614109490186272388025000000 : Int) = (14989745502814867905036900283571896849634521 : Int) * 2091987782978873614109490186272388025000000 * 83679511319154944564379607450895521 := rfl
  have hBridge21 : ((q11EdgeS004G021082F00U ^ 2) + (q11EdgeS004G021082Y ^ 2)) = N3.frac (14989745502814867905036900283571896849634521) (2091987782978873614109490186272388025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G021082F00LogArgument = N3.frac (14989745502814867905036900283571896849634521) (2091987782978873614109490186272388025000000) := rfl
  have hInt23 : (2091987782978873614109490186272388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2091987782978873614109490186272388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14989745502814867905036900283571896849634521 : Int) * 2091987782978873614109490186272388025000000 = (14989745502814867905036900283571896849634521 : Int) * 2091987782978873614109490186272388025000000 := rfl
  have hBridge26 : ((q11EdgeS004G021082F00U ^ 2) + (q11EdgeS004G021082Y ^ 2)) = q11EdgeS004G021082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G021082F00AtanArgument_exact : q11EdgeS004G021082F00U / q11EdgeS004G021082Y = q11EdgeS004G021082F00AtanArgument := by
  have hBridge1 : q11EdgeS004G021082F00U = N3.frac (3701690420212505154789) (1446370555210134805000) := rfl
  have hBridge2 : q11EdgeS004G021082Y = N3.frac (226912629505000000) (289274111042026961) := rfl
  have hInt3 : (1446370555210134805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (289274111042026961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1134563147525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (226912629505000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3701690420212505154789 : Int) * 289274111042026961 * (1134563147525000000000 : Int) = (3701690420212505154789 : Int) * 1446370555210134805000 * (226912629505000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G021082F00U / q11EdgeS004G021082Y) = N3.frac (3701690420212505154789) (1134563147525000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G021082F00AtanArgument = N3.frac (3701690420212505154789) (1134563147525000000000) := rfl
  have hInt10 : (1134563147525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1134563147525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3701690420212505154789 : Int) * 1134563147525000000000 = (3701690420212505154789 : Int) * 1134563147525000000000 := rfl
  have hBridge13 : (q11EdgeS004G021082F00U / q11EdgeS004G021082Y) = q11EdgeS004G021082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G021082F00LogK : Int := 3
def q11EdgeS004G021082F00LogDown : Rat := ((492396502379 : Rat) / 549755813888)
def q11EdgeS004G021082F00LogUp : Rat := ((984793004759 : Rat) / 1099511627776)
def q11EdgeS004G021082F00LogY : Rat := ((-57359311509 : Rat) / 1042152316267)
theorem q11EdgeS004G021082F00LogK_exact : logRed q11EdgeS004G021082F00LogArgument = q11EdgeS004G021082F00LogK := by
  have hBridge1 : q11EdgeS004G021082F00LogArgument = N3.frac (14989745502814867905036900283571896849634521) (2091987782978873614109490186272388025000000) := rfl
  have hInt2 : (2091987782978873614109490186272388025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-361432251402994866945575029599574965452119 : Int) * 14989745502814867905036900283571896849634521 + (2589774906489024951291551867650565863226027 : Int) * 2091987782978873614109490186272388025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G021082F00LogArgument.num = (14989745502814867905036900283571896849634521 : Int) ∧ q11EdgeS004G021082F00LogArgument.den = (2091987782978873614109490186272388025000000 : Nat) := N3.canonical hInt2 (-361432251402994866945575029599574965452119) (2589774906489024951291551867650565863226027) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 14989745502814867905036900283571896849634521 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (14989745502814867905036900283571896849634521 : Nat) < 2 ^ (143 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 14989745502814867905036900283571896849634521 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 2091987782978873614109490186272388025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (2091987782978873614109490186272388025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 2091987782978873614109490186272388025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (2091987782978873614109490186272388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (16735902263830988912875921490179104200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14989745502814867905036900283571896849634521 : Int) * 1 * (16735902263830988912875921490179104200000000 : Int) = (14989745502814867905036900283571896849634521 : Int) * 2091987782978873614109490186272388025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS004G021082F00LogArgument / pow2z (3 : Int)) = N3.frac (14989745502814867905036900283571896849634521) (16735902263830988912875921490179104200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (16735902263830988912875921490179104200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16735902263830988912875921490179104199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (14989745502814867905036900283571896849634521 : Int) * 3 ≤ (4 : Int) * 16735902263830988912875921490179104200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21974372546879351936392985110000726251096437 rfl
  have hBridge42 : (q11EdgeS004G021082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (16735902263830988912875921490179104200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16735902263830988912875921490179104199999999 rfl
  have hInt45 : (2 : Int) * 16735902263830988912875921490179104200000000 ≤ (14989745502814867905036900283571896849634521 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11497431980782625889358857870357482148903563 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G021082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 140 = 3 := rfl
  have he : (Nat.log2 q11EdgeS004G021082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G021082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 14989745502814867905036900283571896849634521 : Int) - (Nat.log2 2091987782978873614109490186272388025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G021082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS004G021082F00LogDown_exact : rdn (q11EdgeS004G021082F00LogArgument / pow2z q11EdgeS004G021082F00LogK) = q11EdgeS004G021082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G021082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS004G021082F00LogK]
  have hBridge8 : pow2z q11EdgeS004G021082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082F00LogArgument = N3.frac (14989745502814867905036900283571896849634521) (2091987782978873614109490186272388025000000) := rfl
  have hInt10 : (2091987782978873614109490186272388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (16735902263830988912875921490179104200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14989745502814867905036900283571896849634521 : Int) * 1 * (16735902263830988912875921490179104200000000 : Int) = (14989745502814867905036900283571896849634521 : Int) * 2091987782978873614109490186272388025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS004G021082F00LogArgument / pow2z q11EdgeS004G021082F00LogK) = N3.frac (14989745502814867905036900283571896849634521) (16735902263830988912875921490179104200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (16735902263830988912875921490179104200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (984793004758 : Int) * 16735902263830988912875921490179104200000000 ≤ (14989745502814867905036900283571896849634521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13616964455878620593947283966840711792055296 rfl
  have hInt18 : (14989745502814867905036900283571896849634521 : Int) * 1099511627776 < ((984793004758 : Int)+1) * 16735902263830988912875921490179104200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3118937807952368318928637523338392407944703 rfl
  have hBridge19 : (rdn (q11EdgeS004G021082F00LogArgument / pow2z q11EdgeS004G021082F00LogK)) = N3.frac (984793004758) 1099511627776 := root129_rdn_cert (984793004758 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G021082F00LogDown = N3.frac (492396502379) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (984793004758 : Int) * 549755813888 = (492396502379 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G021082F00LogArgument / pow2z q11EdgeS004G021082F00LogK)) = q11EdgeS004G021082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G021082F00LogUp_exact : rup (q11EdgeS004G021082F00LogArgument / pow2z q11EdgeS004G021082F00LogK) = q11EdgeS004G021082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G021082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS004G021082F00LogK]
  have hBridge8 : pow2z q11EdgeS004G021082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082F00LogArgument = N3.frac (14989745502814867905036900283571896849634521) (2091987782978873614109490186272388025000000) := rfl
  have hInt10 : (2091987782978873614109490186272388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (16735902263830988912875921490179104200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14989745502814867905036900283571896849634521 : Int) * 1 * (16735902263830988912875921490179104200000000 : Int) = (14989745502814867905036900283571896849634521 : Int) * 2091987782978873614109490186272388025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS004G021082F00LogArgument / pow2z q11EdgeS004G021082F00LogK) = N3.frac (14989745502814867905036900283571896849634521) (16735902263830988912875921490179104200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (16735902263830988912875921490179104200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((984793004759 : Int)-1) * 16735902263830988912875921490179104200000000 < (14989745502814867905036900283571896849634521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13616964455878620593947283966840711792055295 rfl
  have hInt18 : (14989745502814867905036900283571896849634521 : Int) * 1099511627776 ≤ (984793004759 : Int) * 16735902263830988912875921490179104200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3118937807952368318928637523338392407944704 rfl
  have hBridge19 : (rup (q11EdgeS004G021082F00LogArgument / pow2z q11EdgeS004G021082F00LogK)) = N3.frac (984793004759) 1099511627776 := root129_rup_cert (984793004759 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G021082F00LogUp = N3.frac (984793004759) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (984793004759 : Int) * 1099511627776 = (984793004759 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G021082F00LogArgument / pow2z q11EdgeS004G021082F00LogK)) = q11EdgeS004G021082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G021082F00LogY_exact : logCoordinate q11EdgeS004G021082F00LogDown = q11EdgeS004G021082F00LogY := by
  have hBridge1 : q11EdgeS004G021082F00LogDown = N3.frac (492396502379) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((492396502379 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-57359311509 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G021082F00LogDown - (1 : Rat)) = N3.frac (-57359311509) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((492396502379 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1042152316267 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G021082F00LogDown + (1 : Rat)) = N3.frac (1042152316267) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1042152316267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1042152316267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-57359311509 : Int) * 549755813888 * (1042152316267 : Int) = (-57359311509 : Int) * 549755813888 * (1042152316267 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G021082F00LogDown - (1 : Rat)) / (q11EdgeS004G021082F00LogDown + (1 : Rat))) = N3.frac (-57359311509) (1042152316267) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G021082F00LogDown = ((q11EdgeS004G021082F00LogDown - (1 : Rat)) / (q11EdgeS004G021082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G021082F00LogDown = N3.frac (-57359311509) (1042152316267) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G021082F00LogY = N3.frac (-57359311509) (1042152316267) := rfl
  have hInt23 : (1042152316267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1042152316267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-57359311509 : Int) * 1042152316267 = (-57359311509 : Int) * 1042152316267 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G021082F00LogDown = q11EdgeS004G021082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G021082F00LogH0 : Rat := ((582387207344010656922875567027909925325050226348351498408692462139809909836043833533242769751371104098388831399766183606828 : Rat) / 581798652033688661546613997579835390143118128736037916243548268798017719339217899977946261598694308003469392672827750547865)
def q11EdgeS004G021082F00LogH1 : Rat := ((536661793434294183266289351624520529308854539301291368615695375838726804407021673873069419002394369 : Rat) / 1607058066978187229513904210130229823024873502859997282013593180535840645267378291151249730565544355)
def q11EdgeS004G021082F00LogH2 : Rat := ((98859598096706267030756643168092702598720055469389897233933310048280091488 : Rat) / 493228221675052000603014676877948815688656195994439593246267553920533289065)
def q11EdgeS004G021082F00LogH3 : Rat := ((13005949477758762321360204550257482490404701436935 : Rat) / 90827114584915451400220769934099676668184755821117)
def q11EdgeS004G021082F00LogH4 : Rat := ((11976506768858483619681908 : Rat) / 107522063579766646088713611)
def q11EdgeS004G021082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G021082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G021082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G021082F00LogP1 : Rat := ((3290090616786499857081 : Rat) / 1086081450300673192815289)
def q11EdgeS004G021082F00LogP2 : Rat := ((10824696266666571055153660528980433425840561 : Rat) / 1179572916687213654548321687455839956729672153521)
def q11EdgeS004G021082F00LogP3 : Rat := ((35614231616523541096136769343606805436507863406344612438792862441 : Rat) / 1281112264091044157410427732150516404386119989595946995444850789403982569)
def q11EdgeS004G021082F00LogP4 : Rat := ((117174049265585201179935335340140829330368119860296612635851978596657874826009392794721 : Rat) / 1391392265781980285293423558554311535086470565246750893518262493970424801097297221775973792697441)
def q11EdgeS004G021082F00LogP5 : Rat := ((385513240019580935151562188029258284508144285768672455413045583470262922790498625456679151612747657671269401 : Rat) / 1511165329957632887134062331376195818553553581132566016217008490384461608673293246695964315840764436372647773176175975449)
def q11EdgeS004G021082F00LogP6 : Rat := ((1268373493635384999172892947713706205259398979993622309469727386565218453548052106364139297870347435580522232454211913166348478481 : Rat) / 1641248633204481269256379936886042062119065469716067032008559840753747443707768919845071919406355030331482891732198212889206760286995798055839761)
theorem q11EdgeS004G021082F00LogH6_exact : hsum (q11EdgeS004G021082F00LogY ^ 2) 6 0 = q11EdgeS004G021082F00LogH6 := by
  have hBridge1 : q11EdgeS004G021082F00LogY = N3.frac (-57359311509) (1042152316267) := rfl
  have hInt2 : (1042152316267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1042152316267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1086081450300673192815289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-57359311509 : Int) * (-57359311509 : Int) * (1086081450300673192815289 : Int) = (3290090616786499857081 : Int) * 1042152316267 * 1042152316267 := rfl
  have hBridge6 : (q11EdgeS004G021082F00LogY * q11EdgeS004G021082F00LogY) = N3.frac (3290090616786499857081) (1086081450300673192815289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082F00LogY ^ 2) = (q11EdgeS004G021082F00LogY * q11EdgeS004G021082F00LogY) := pow_two q11EdgeS004G021082F00LogY
  have hBridge8 : (q11EdgeS004G021082F00LogY ^ 2) = N3.frac (3290090616786499857081) (1086081450300673192815289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G021082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G021082F00LogH5_exact : hsum (q11EdgeS004G021082F00LogY ^ 2) 5 1 = q11EdgeS004G021082F00LogH5 := by
  have hBridge1 : q11EdgeS004G021082F00LogY = N3.frac (-57359311509) (1042152316267) := rfl
  have hInt2 : (1042152316267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1042152316267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1086081450300673192815289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-57359311509 : Int) * (-57359311509 : Int) * (1086081450300673192815289 : Int) = (3290090616786499857081 : Int) * 1042152316267 * 1042152316267 := rfl
  have hBridge6 : (q11EdgeS004G021082F00LogY * q11EdgeS004G021082F00LogY) = N3.frac (3290090616786499857081) (1086081450300673192815289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082F00LogY ^ 2) = (q11EdgeS004G021082F00LogY * q11EdgeS004G021082F00LogY) := pow_two q11EdgeS004G021082F00LogY
  have hBridge8 : (q11EdgeS004G021082F00LogY ^ 2) = N3.frac (3290090616786499857081) (1086081450300673192815289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G021082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1086081450300673192815289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3290090616786499857081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1086081450300673192815289 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G021082F00LogY ^ 2) * q11EdgeS004G021082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G021082F00LogY ^ 2) * q11EdgeS004G021082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G021082F00LogY ^ 2) * q11EdgeS004G021082F00LogH6)) = q11EdgeS004G021082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G021082F00LogY ^ 2) 5 0 q11EdgeS004G021082F00LogH6 q11EdgeS004G021082F00LogH5 q11EdgeS004G021082F00LogH6_exact hBridge32
theorem q11EdgeS004G021082F00LogH4_exact : hsum (q11EdgeS004G021082F00LogY ^ 2) 4 2 = q11EdgeS004G021082F00LogH4 := by
  have hBridge1 : q11EdgeS004G021082F00LogY = N3.frac (-57359311509) (1042152316267) := rfl
  have hInt2 : (1042152316267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1042152316267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1086081450300673192815289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-57359311509 : Int) * (-57359311509 : Int) * (1086081450300673192815289 : Int) = (3290090616786499857081 : Int) * 1042152316267 * 1042152316267 := rfl
  have hBridge6 : (q11EdgeS004G021082F00LogY * q11EdgeS004G021082F00LogY) = N3.frac (3290090616786499857081) (1086081450300673192815289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082F00LogY ^ 2) = (q11EdgeS004G021082F00LogY * q11EdgeS004G021082F00LogY) := pow_two q11EdgeS004G021082F00LogY
  have hBridge8 : (q11EdgeS004G021082F00LogY ^ 2) = N3.frac (3290090616786499857081) (1086081450300673192815289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082F00LogH4 = N3.frac (11976506768858483619681908) (107522063579766646088713611) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G021082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1086081450300673192815289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11946895953307405120968179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3290090616786499857081 : Int) * (1 : Int) * (11946895953307405120968179 : Int) = (3290090616786499857081 : Int) * 1086081450300673192815289 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G021082F00LogY ^ 2) * q11EdgeS004G021082F00LogH5) = N3.frac (3290090616786499857081) (11946895953307405120968179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11946895953307405120968179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (107522063579766646088713611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11946895953307405120968179 + (3290090616786499857081 : Int) * 9) * (107522063579766646088713611 : Int) = (11976506768858483619681908 : Int) * 9 * 11946895953307405120968179 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G021082F00LogY ^ 2) * q11EdgeS004G021082F00LogH5)) = N3.frac (11976506768858483619681908) (107522063579766646088713611) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (107522063579766646088713611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (107522063579766646088713611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11976506768858483619681908 : Int) * 107522063579766646088713611 = (11976506768858483619681908 : Int) * 107522063579766646088713611 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G021082F00LogY ^ 2) * q11EdgeS004G021082F00LogH5)) = q11EdgeS004G021082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G021082F00LogY ^ 2) 4 1 q11EdgeS004G021082F00LogH5 q11EdgeS004G021082F00LogH4 q11EdgeS004G021082F00LogH5_exact hBridge32
theorem q11EdgeS004G021082F00LogH3_exact : hsum (q11EdgeS004G021082F00LogY ^ 2) 3 3 = q11EdgeS004G021082F00LogH3 := by
  have hBridge1 : q11EdgeS004G021082F00LogY = N3.frac (-57359311509) (1042152316267) := rfl
  have hInt2 : (1042152316267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1042152316267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1086081450300673192815289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-57359311509 : Int) * (-57359311509 : Int) * (1086081450300673192815289 : Int) = (3290090616786499857081 : Int) * 1042152316267 * 1042152316267 := rfl
  have hBridge6 : (q11EdgeS004G021082F00LogY * q11EdgeS004G021082F00LogY) = N3.frac (3290090616786499857081) (1086081450300673192815289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082F00LogY ^ 2) = (q11EdgeS004G021082F00LogY * q11EdgeS004G021082F00LogY) := pow_two q11EdgeS004G021082F00LogY
  have hBridge8 : (q11EdgeS004G021082F00LogY ^ 2) = N3.frac (3290090616786499857081) (1086081450300673192815289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082F00LogH3 = N3.frac (13005949477758762321360204550257482490404701436935) (90827114584915451400220769934099676668184755821117) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G021082F00LogH4 = N3.frac (11976506768858483619681908) (107522063579766646088713611) := rfl
  have hInt19 : (1086081450300673192815289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (107522063579766646088713611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12975302083559350200031538562014239524026393688731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3290090616786499857081 : Int) * (11976506768858483619681908 : Int) * (12975302083559350200031538562014239524026393688731 : Int) = (4378199171344588761237998320463280911186821172 : Int) * 1086081450300673192815289 * 107522063579766646088713611 := rfl
  have hBridge23 : ((q11EdgeS004G021082F00LogY ^ 2) * q11EdgeS004G021082F00LogH4) = N3.frac (4378199171344588761237998320463280911186821172) (12975302083559350200031538562014239524026393688731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12975302083559350200031538562014239524026393688731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (90827114584915451400220769934099676668184755821117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12975302083559350200031538562014239524026393688731 + (4378199171344588761237998320463280911186821172 : Int) * 7) * (90827114584915451400220769934099676668184755821117 : Int) = (13005949477758762321360204550257482490404701436935 : Int) * 7 * 12975302083559350200031538562014239524026393688731 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G021082F00LogY ^ 2) * q11EdgeS004G021082F00LogH4)) = N3.frac (13005949477758762321360204550257482490404701436935) (90827114584915451400220769934099676668184755821117) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (90827114584915451400220769934099676668184755821117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (90827114584915451400220769934099676668184755821117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13005949477758762321360204550257482490404701436935 : Int) * 90827114584915451400220769934099676668184755821117 = (13005949477758762321360204550257482490404701436935 : Int) * 90827114584915451400220769934099676668184755821117 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G021082F00LogY ^ 2) * q11EdgeS004G021082F00LogH4)) = q11EdgeS004G021082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G021082F00LogY ^ 2) 3 2 q11EdgeS004G021082F00LogH4 q11EdgeS004G021082F00LogH3 q11EdgeS004G021082F00LogH4_exact hBridge32
theorem q11EdgeS004G021082F00LogH2_exact : hsum (q11EdgeS004G021082F00LogY ^ 2) 2 4 = q11EdgeS004G021082F00LogH2 := by
  have hBridge1 : q11EdgeS004G021082F00LogY = N3.frac (-57359311509) (1042152316267) := rfl
  have hInt2 : (1042152316267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1042152316267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1086081450300673192815289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-57359311509 : Int) * (-57359311509 : Int) * (1086081450300673192815289 : Int) = (3290090616786499857081 : Int) * 1042152316267 * 1042152316267 := rfl
  have hBridge6 : (q11EdgeS004G021082F00LogY * q11EdgeS004G021082F00LogY) = N3.frac (3290090616786499857081) (1086081450300673192815289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082F00LogY ^ 2) = (q11EdgeS004G021082F00LogY * q11EdgeS004G021082F00LogY) := pow_two q11EdgeS004G021082F00LogY
  have hBridge8 : (q11EdgeS004G021082F00LogY ^ 2) = N3.frac (3290090616786499857081) (1086081450300673192815289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082F00LogH2 = N3.frac (98859598096706267030756643168092702598720055469389897233933310048280091488) (493228221675052000603014676877948815688656195994439593246267553920533289065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G021082F00LogH3 = N3.frac (13005949477758762321360204550257482490404701436935) (90827114584915451400220769934099676668184755821117) := rfl
  have hInt19 : (1086081450300673192815289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (90827114584915451400220769934099676668184755821117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (98645644335010400120602935375589763137731239198887918649253510784106657813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3290090616786499857081 : Int) * (13005949477758762321360204550257482490404701436935 : Int) * (98645644335010400120602935375589763137731239198887918649253510784106657813 : Int) = (42790752339173382030741558500587892197763254100395716935959852834686735 : Int) * 1086081450300673192815289 * 90827114584915451400220769934099676668184755821117 := rfl
  have hBridge23 : ((q11EdgeS004G021082F00LogY ^ 2) * q11EdgeS004G021082F00LogH3) = N3.frac (42790752339173382030741558500587892197763254100395716935959852834686735) (98645644335010400120602935375589763137731239198887918649253510784106657813) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (98645644335010400120602935375589763137731239198887918649253510784106657813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (493228221675052000603014676877948815688656195994439593246267553920533289065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 98645644335010400120602935375589763137731239198887918649253510784106657813 + (42790752339173382030741558500587892197763254100395716935959852834686735 : Int) * 5) * (493228221675052000603014676877948815688656195994439593246267553920533289065 : Int) = (98859598096706267030756643168092702598720055469389897233933310048280091488 : Int) * 5 * 98645644335010400120602935375589763137731239198887918649253510784106657813 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G021082F00LogY ^ 2) * q11EdgeS004G021082F00LogH3)) = N3.frac (98859598096706267030756643168092702598720055469389897233933310048280091488) (493228221675052000603014676877948815688656195994439593246267553920533289065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (493228221675052000603014676877948815688656195994439593246267553920533289065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (493228221675052000603014676877948815688656195994439593246267553920533289065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (98859598096706267030756643168092702598720055469389897233933310048280091488 : Int) * 493228221675052000603014676877948815688656195994439593246267553920533289065 = (98859598096706267030756643168092702598720055469389897233933310048280091488 : Int) * 493228221675052000603014676877948815688656195994439593246267553920533289065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G021082F00LogY ^ 2) * q11EdgeS004G021082F00LogH3)) = q11EdgeS004G021082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G021082F00LogY ^ 2) 2 3 q11EdgeS004G021082F00LogH3 q11EdgeS004G021082F00LogH2 q11EdgeS004G021082F00LogH3_exact hBridge32
theorem q11EdgeS004G021082F00LogH1_exact : hsum (q11EdgeS004G021082F00LogY ^ 2) 1 5 = q11EdgeS004G021082F00LogH1 := by
  have hBridge1 : q11EdgeS004G021082F00LogY = N3.frac (-57359311509) (1042152316267) := rfl
  have hInt2 : (1042152316267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1042152316267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1086081450300673192815289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-57359311509 : Int) * (-57359311509 : Int) * (1086081450300673192815289 : Int) = (3290090616786499857081 : Int) * 1042152316267 * 1042152316267 := rfl
  have hBridge6 : (q11EdgeS004G021082F00LogY * q11EdgeS004G021082F00LogY) = N3.frac (3290090616786499857081) (1086081450300673192815289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082F00LogY ^ 2) = (q11EdgeS004G021082F00LogY * q11EdgeS004G021082F00LogY) := pow_two q11EdgeS004G021082F00LogY
  have hBridge8 : (q11EdgeS004G021082F00LogY ^ 2) = N3.frac (3290090616786499857081) (1086081450300673192815289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082F00LogH1 = N3.frac (536661793434294183266289351624520529308854539301291368615695375838726804407021673873069419002394369) (1607058066978187229513904210130229823024873502859997282013593180535840645267378291151249730565544355) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G021082F00LogH2 = N3.frac (98859598096706267030756643168092702598720055469389897233933310048280091488) (493228221675052000603014676877948815688656195994439593246267553920533289065) := rfl
  have hInt19 : (1086081450300673192815289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (493228221675052000603014676877948815688656195994439593246267553920533289065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (535686022326062409837968070043409941008291167619999094004531060178613548422459430383749910188514785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3290090616786499857081 : Int) * (98859598096706267030756643168092702598720055469389897233933310048280091488 : Int) * (535686022326062409837968070043409941008291167619999094004531060178613548422459430383749910188514785 : Int) = (325257036077257809440427193703529433521123893764091537054771886704418661520747829773169604626528 : Int) * 1086081450300673192815289 * 493228221675052000603014676877948815688656195994439593246267553920533289065 := rfl
  have hBridge23 : ((q11EdgeS004G021082F00LogY ^ 2) * q11EdgeS004G021082F00LogH2) = N3.frac (325257036077257809440427193703529433521123893764091537054771886704418661520747829773169604626528) (535686022326062409837968070043409941008291167619999094004531060178613548422459430383749910188514785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (535686022326062409837968070043409941008291167619999094004531060178613548422459430383749910188514785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1607058066978187229513904210130229823024873502859997282013593180535840645267378291151249730565544355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 535686022326062409837968070043409941008291167619999094004531060178613548422459430383749910188514785 + (325257036077257809440427193703529433521123893764091537054771886704418661520747829773169604626528 : Int) * 3) * (1607058066978187229513904210130229823024873502859997282013593180535840645267378291151249730565544355 : Int) = (536661793434294183266289351624520529308854539301291368615695375838726804407021673873069419002394369 : Int) * 3 * 535686022326062409837968070043409941008291167619999094004531060178613548422459430383749910188514785 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G021082F00LogY ^ 2) * q11EdgeS004G021082F00LogH2)) = N3.frac (536661793434294183266289351624520529308854539301291368615695375838726804407021673873069419002394369) (1607058066978187229513904210130229823024873502859997282013593180535840645267378291151249730565544355) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1607058066978187229513904210130229823024873502859997282013593180535840645267378291151249730565544355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1607058066978187229513904210130229823024873502859997282013593180535840645267378291151249730565544355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (536661793434294183266289351624520529308854539301291368615695375838726804407021673873069419002394369 : Int) * 1607058066978187229513904210130229823024873502859997282013593180535840645267378291151249730565544355 = (536661793434294183266289351624520529308854539301291368615695375838726804407021673873069419002394369 : Int) * 1607058066978187229513904210130229823024873502859997282013593180535840645267378291151249730565544355 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G021082F00LogY ^ 2) * q11EdgeS004G021082F00LogH2)) = q11EdgeS004G021082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G021082F00LogY ^ 2) 1 4 q11EdgeS004G021082F00LogH2 q11EdgeS004G021082F00LogH1 q11EdgeS004G021082F00LogH2_exact hBridge32
theorem q11EdgeS004G021082F00LogH0_exact : hsum (q11EdgeS004G021082F00LogY ^ 2) 0 6 = q11EdgeS004G021082F00LogH0 := by
  have hBridge1 : q11EdgeS004G021082F00LogY = N3.frac (-57359311509) (1042152316267) := rfl
  have hInt2 : (1042152316267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1042152316267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1086081450300673192815289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-57359311509 : Int) * (-57359311509 : Int) * (1086081450300673192815289 : Int) = (3290090616786499857081 : Int) * 1042152316267 * 1042152316267 := rfl
  have hBridge6 : (q11EdgeS004G021082F00LogY * q11EdgeS004G021082F00LogY) = N3.frac (3290090616786499857081) (1086081450300673192815289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082F00LogY ^ 2) = (q11EdgeS004G021082F00LogY * q11EdgeS004G021082F00LogY) := pow_two q11EdgeS004G021082F00LogY
  have hBridge8 : (q11EdgeS004G021082F00LogY ^ 2) = N3.frac (3290090616786499857081) (1086081450300673192815289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082F00LogH0 = N3.frac (582387207344010656922875567027909925325050226348351498408692462139809909836043833533242769751371104098388831399766183606828) (581798652033688661546613997579835390143118128736037916243548268798017719339217899977946261598694308003469392672827750547865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G021082F00LogH1 = N3.frac (536661793434294183266289351624520529308854539301291368615695375838726804407021673873069419002394369) (1607058066978187229513904210130229823024873502859997282013593180535840645267378291151249730565544355) := rfl
  have hInt19 : (1086081450300673192815289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1607058066978187229513904210130229823024873502859997282013593180535840645267378291151249730565544355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (581798652033688661546613997579835390143118128736037916243548268798017719339217899977946261598694308003469392672827750547865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3290090616786499857081 : Int) * (536661793434294183266289351624520529308854539301291368615695375838726804407021673873069419002394369 : Int) * (581798652033688661546613997579835390143118128736037916243548268798017719339217899977946261598694308003469392672827750547865 : Int) = (588555310321995376261569448074535181932097612313582165144193341792190496825933555296508152676796094919438726938433058963 : Int) * 1086081450300673192815289 * 1607058066978187229513904210130229823024873502859997282013593180535840645267378291151249730565544355 := rfl
  have hBridge23 : ((q11EdgeS004G021082F00LogY ^ 2) * q11EdgeS004G021082F00LogH1) = N3.frac (588555310321995376261569448074535181932097612313582165144193341792190496825933555296508152676796094919438726938433058963) (581798652033688661546613997579835390143118128736037916243548268798017719339217899977946261598694308003469392672827750547865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (581798652033688661546613997579835390143118128736037916243548268798017719339217899977946261598694308003469392672827750547865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (581798652033688661546613997579835390143118128736037916243548268798017719339217899977946261598694308003469392672827750547865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 581798652033688661546613997579835390143118128736037916243548268798017719339217899977946261598694308003469392672827750547865 + (588555310321995376261569448074535181932097612313582165144193341792190496825933555296508152676796094919438726938433058963 : Int) * 1) * (581798652033688661546613997579835390143118128736037916243548268798017719339217899977946261598694308003469392672827750547865 : Int) = (582387207344010656922875567027909925325050226348351498408692462139809909836043833533242769751371104098388831399766183606828 : Int) * 1 * 581798652033688661546613997579835390143118128736037916243548268798017719339217899977946261598694308003469392672827750547865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G021082F00LogY ^ 2) * q11EdgeS004G021082F00LogH1)) = N3.frac (582387207344010656922875567027909925325050226348351498408692462139809909836043833533242769751371104098388831399766183606828) (581798652033688661546613997579835390143118128736037916243548268798017719339217899977946261598694308003469392672827750547865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (581798652033688661546613997579835390143118128736037916243548268798017719339217899977946261598694308003469392672827750547865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (581798652033688661546613997579835390143118128736037916243548268798017719339217899977946261598694308003469392672827750547865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (582387207344010656922875567027909925325050226348351498408692462139809909836043833533242769751371104098388831399766183606828 : Int) * 581798652033688661546613997579835390143118128736037916243548268798017719339217899977946261598694308003469392672827750547865 = (582387207344010656922875567027909925325050226348351498408692462139809909836043833533242769751371104098388831399766183606828 : Int) * 581798652033688661546613997579835390143118128736037916243548268798017719339217899977946261598694308003469392672827750547865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G021082F00LogY ^ 2) * q11EdgeS004G021082F00LogH1)) = q11EdgeS004G021082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G021082F00LogY ^ 2) 0 5 q11EdgeS004G021082F00LogH1 q11EdgeS004G021082F00LogH0 q11EdgeS004G021082F00LogH1_exact hBridge32
theorem q11EdgeS004G021082F00LogP0_exact : (q11EdgeS004G021082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G021082F00LogP0 := by
  have hBridge1 : q11EdgeS004G021082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G021082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G021082F00LogP1_exact : (q11EdgeS004G021082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G021082F00LogP1 := by
  have hBridge1 : q11EdgeS004G021082F00LogP1 = N3.frac (3290090616786499857081) (1086081450300673192815289) := rfl
  have hBridge2 : q11EdgeS004G021082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G021082F00LogY = N3.frac (-57359311509) (1042152316267) := rfl
  have hInt4 : (1042152316267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1042152316267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1086081450300673192815289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-57359311509 : Int) * (-57359311509 : Int) * (1086081450300673192815289 : Int) = (3290090616786499857081 : Int) * 1042152316267 * 1042152316267 := rfl
  have hBridge8 : (q11EdgeS004G021082F00LogY * q11EdgeS004G021082F00LogY) = N3.frac (3290090616786499857081) (1086081450300673192815289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082F00LogY ^ 2) = (q11EdgeS004G021082F00LogY * q11EdgeS004G021082F00LogY) := pow_two q11EdgeS004G021082F00LogY
  have hBridge10 : (q11EdgeS004G021082F00LogY ^ 2) = N3.frac (3290090616786499857081) (1086081450300673192815289) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1086081450300673192815289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1086081450300673192815289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3290090616786499857081 : Int) * (1086081450300673192815289 : Int) = (3290090616786499857081 : Int) * 1 * 1086081450300673192815289 := rfl
  have hBridge15 : (q11EdgeS004G021082F00LogP0 * (q11EdgeS004G021082F00LogY ^ 2)) = N3.frac (3290090616786499857081) (1086081450300673192815289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1086081450300673192815289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1086081450300673192815289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3290090616786499857081 : Int) * 1086081450300673192815289 = (3290090616786499857081 : Int) * 1086081450300673192815289 := rfl
  have hBridge19 : (q11EdgeS004G021082F00LogP0 * (q11EdgeS004G021082F00LogY ^ 2)) = q11EdgeS004G021082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082F00LogY ^ 2) 0 q11EdgeS004G021082F00LogP0 q11EdgeS004G021082F00LogP1 q11EdgeS004G021082F00LogP0_exact hBridge19
theorem q11EdgeS004G021082F00LogP2_exact : (q11EdgeS004G021082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G021082F00LogP2 := by
  have hBridge1 : q11EdgeS004G021082F00LogP2 = N3.frac (10824696266666571055153660528980433425840561) (1179572916687213654548321687455839956729672153521) := rfl
  have hBridge2 : q11EdgeS004G021082F00LogP1 = N3.frac (3290090616786499857081) (1086081450300673192815289) := rfl
  have hBridge3 : q11EdgeS004G021082F00LogY = N3.frac (-57359311509) (1042152316267) := rfl
  have hInt4 : (1042152316267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1042152316267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1086081450300673192815289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-57359311509 : Int) * (-57359311509 : Int) * (1086081450300673192815289 : Int) = (3290090616786499857081 : Int) * 1042152316267 * 1042152316267 := rfl
  have hBridge8 : (q11EdgeS004G021082F00LogY * q11EdgeS004G021082F00LogY) = N3.frac (3290090616786499857081) (1086081450300673192815289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082F00LogY ^ 2) = (q11EdgeS004G021082F00LogY * q11EdgeS004G021082F00LogY) := pow_two q11EdgeS004G021082F00LogY
  have hBridge10 : (q11EdgeS004G021082F00LogY ^ 2) = N3.frac (3290090616786499857081) (1086081450300673192815289) := hBridge9.trans hBridge8
  have hInt11 : (1086081450300673192815289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1086081450300673192815289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1179572916687213654548321687455839956729672153521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3290090616786499857081 : Int) * (3290090616786499857081 : Int) * (1179572916687213654548321687455839956729672153521 : Int) = (10824696266666571055153660528980433425840561 : Int) * 1086081450300673192815289 * 1086081450300673192815289 := rfl
  have hBridge15 : (q11EdgeS004G021082F00LogP1 * (q11EdgeS004G021082F00LogY ^ 2)) = N3.frac (10824696266666571055153660528980433425840561) (1179572916687213654548321687455839956729672153521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1179572916687213654548321687455839956729672153521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1179572916687213654548321687455839956729672153521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10824696266666571055153660528980433425840561 : Int) * 1179572916687213654548321687455839956729672153521 = (10824696266666571055153660528980433425840561 : Int) * 1179572916687213654548321687455839956729672153521 := rfl
  have hBridge19 : (q11EdgeS004G021082F00LogP1 * (q11EdgeS004G021082F00LogY ^ 2)) = q11EdgeS004G021082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082F00LogY ^ 2) 1 q11EdgeS004G021082F00LogP1 q11EdgeS004G021082F00LogP2 q11EdgeS004G021082F00LogP1_exact hBridge19
theorem q11EdgeS004G021082F00LogP3_exact : (q11EdgeS004G021082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G021082F00LogP3 := by
  have hBridge1 : q11EdgeS004G021082F00LogP3 = N3.frac (35614231616523541096136769343606805436507863406344612438792862441) (1281112264091044157410427732150516404386119989595946995444850789403982569) := rfl
  have hBridge2 : q11EdgeS004G021082F00LogP2 = N3.frac (10824696266666571055153660528980433425840561) (1179572916687213654548321687455839956729672153521) := rfl
  have hBridge3 : q11EdgeS004G021082F00LogY = N3.frac (-57359311509) (1042152316267) := rfl
  have hInt4 : (1042152316267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1042152316267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1086081450300673192815289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-57359311509 : Int) * (-57359311509 : Int) * (1086081450300673192815289 : Int) = (3290090616786499857081 : Int) * 1042152316267 * 1042152316267 := rfl
  have hBridge8 : (q11EdgeS004G021082F00LogY * q11EdgeS004G021082F00LogY) = N3.frac (3290090616786499857081) (1086081450300673192815289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082F00LogY ^ 2) = (q11EdgeS004G021082F00LogY * q11EdgeS004G021082F00LogY) := pow_two q11EdgeS004G021082F00LogY
  have hBridge10 : (q11EdgeS004G021082F00LogY ^ 2) = N3.frac (3290090616786499857081) (1086081450300673192815289) := hBridge9.trans hBridge8
  have hInt11 : (1179572916687213654548321687455839956729672153521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1086081450300673192815289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1281112264091044157410427732150516404386119989595946995444850789403982569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10824696266666571055153660528980433425840561 : Int) * (3290090616786499857081 : Int) * (1281112264091044157410427732150516404386119989595946995444850789403982569 : Int) = (35614231616523541096136769343606805436507863406344612438792862441 : Int) * 1179572916687213654548321687455839956729672153521 * 1086081450300673192815289 := rfl
  have hBridge15 : (q11EdgeS004G021082F00LogP2 * (q11EdgeS004G021082F00LogY ^ 2)) = N3.frac (35614231616523541096136769343606805436507863406344612438792862441) (1281112264091044157410427732150516404386119989595946995444850789403982569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1281112264091044157410427732150516404386119989595946995444850789403982569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1281112264091044157410427732150516404386119989595946995444850789403982569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (35614231616523541096136769343606805436507863406344612438792862441 : Int) * 1281112264091044157410427732150516404386119989595946995444850789403982569 = (35614231616523541096136769343606805436507863406344612438792862441 : Int) * 1281112264091044157410427732150516404386119989595946995444850789403982569 := rfl
  have hBridge19 : (q11EdgeS004G021082F00LogP2 * (q11EdgeS004G021082F00LogY ^ 2)) = q11EdgeS004G021082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082F00LogY ^ 2) 2 q11EdgeS004G021082F00LogP2 q11EdgeS004G021082F00LogP3 q11EdgeS004G021082F00LogP2_exact hBridge19
theorem q11EdgeS004G021082F00LogP4_exact : (q11EdgeS004G021082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G021082F00LogP4 := by
  have hBridge1 : q11EdgeS004G021082F00LogP4 = N3.frac (117174049265585201179935335340140829330368119860296612635851978596657874826009392794721) (1391392265781980285293423558554311535086470565246750893518262493970424801097297221775973792697441) := rfl
  have hBridge2 : q11EdgeS004G021082F00LogP3 = N3.frac (35614231616523541096136769343606805436507863406344612438792862441) (1281112264091044157410427732150516404386119989595946995444850789403982569) := rfl
  have hBridge3 : q11EdgeS004G021082F00LogY = N3.frac (-57359311509) (1042152316267) := rfl
  have hInt4 : (1042152316267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1042152316267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1086081450300673192815289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-57359311509 : Int) * (-57359311509 : Int) * (1086081450300673192815289 : Int) = (3290090616786499857081 : Int) * 1042152316267 * 1042152316267 := rfl
  have hBridge8 : (q11EdgeS004G021082F00LogY * q11EdgeS004G021082F00LogY) = N3.frac (3290090616786499857081) (1086081450300673192815289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082F00LogY ^ 2) = (q11EdgeS004G021082F00LogY * q11EdgeS004G021082F00LogY) := pow_two q11EdgeS004G021082F00LogY
  have hBridge10 : (q11EdgeS004G021082F00LogY ^ 2) = N3.frac (3290090616786499857081) (1086081450300673192815289) := hBridge9.trans hBridge8
  have hInt11 : (1281112264091044157410427732150516404386119989595946995444850789403982569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1086081450300673192815289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1391392265781980285293423558554311535086470565246750893518262493970424801097297221775973792697441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35614231616523541096136769343606805436507863406344612438792862441 : Int) * (3290090616786499857081 : Int) * (1391392265781980285293423558554311535086470565246750893518262493970424801097297221775973792697441 : Int) = (117174049265585201179935335340140829330368119860296612635851978596657874826009392794721 : Int) * 1281112264091044157410427732150516404386119989595946995444850789403982569 * 1086081450300673192815289 := rfl
  have hBridge15 : (q11EdgeS004G021082F00LogP3 * (q11EdgeS004G021082F00LogY ^ 2)) = N3.frac (117174049265585201179935335340140829330368119860296612635851978596657874826009392794721) (1391392265781980285293423558554311535086470565246750893518262493970424801097297221775973792697441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1391392265781980285293423558554311535086470565246750893518262493970424801097297221775973792697441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1391392265781980285293423558554311535086470565246750893518262493970424801097297221775973792697441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (117174049265585201179935335340140829330368119860296612635851978596657874826009392794721 : Int) * 1391392265781980285293423558554311535086470565246750893518262493970424801097297221775973792697441 = (117174049265585201179935335340140829330368119860296612635851978596657874826009392794721 : Int) * 1391392265781980285293423558554311535086470565246750893518262493970424801097297221775973792697441 := rfl
  have hBridge19 : (q11EdgeS004G021082F00LogP3 * (q11EdgeS004G021082F00LogY ^ 2)) = q11EdgeS004G021082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082F00LogY ^ 2) 3 q11EdgeS004G021082F00LogP3 q11EdgeS004G021082F00LogP4 q11EdgeS004G021082F00LogP3_exact hBridge19
theorem q11EdgeS004G021082F00LogP5_exact : (q11EdgeS004G021082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G021082F00LogP5 := by
  have hBridge1 : q11EdgeS004G021082F00LogP5 = N3.frac (385513240019580935151562188029258284508144285768672455413045583470262922790498625456679151612747657671269401) (1511165329957632887134062331376195818553553581132566016217008490384461608673293246695964315840764436372647773176175975449) := rfl
  have hBridge2 : q11EdgeS004G021082F00LogP4 = N3.frac (117174049265585201179935335340140829330368119860296612635851978596657874826009392794721) (1391392265781980285293423558554311535086470565246750893518262493970424801097297221775973792697441) := rfl
  have hBridge3 : q11EdgeS004G021082F00LogY = N3.frac (-57359311509) (1042152316267) := rfl
  have hInt4 : (1042152316267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1042152316267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1086081450300673192815289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-57359311509 : Int) * (-57359311509 : Int) * (1086081450300673192815289 : Int) = (3290090616786499857081 : Int) * 1042152316267 * 1042152316267 := rfl
  have hBridge8 : (q11EdgeS004G021082F00LogY * q11EdgeS004G021082F00LogY) = N3.frac (3290090616786499857081) (1086081450300673192815289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082F00LogY ^ 2) = (q11EdgeS004G021082F00LogY * q11EdgeS004G021082F00LogY) := pow_two q11EdgeS004G021082F00LogY
  have hBridge10 : (q11EdgeS004G021082F00LogY ^ 2) = N3.frac (3290090616786499857081) (1086081450300673192815289) := hBridge9.trans hBridge8
  have hInt11 : (1391392265781980285293423558554311535086470565246750893518262493970424801097297221775973792697441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1086081450300673192815289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1511165329957632887134062331376195818553553581132566016217008490384461608673293246695964315840764436372647773176175975449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (117174049265585201179935335340140829330368119860296612635851978596657874826009392794721 : Int) * (3290090616786499857081 : Int) * (1511165329957632887134062331376195818553553581132566016217008490384461608673293246695964315840764436372647773176175975449 : Int) = (385513240019580935151562188029258284508144285768672455413045583470262922790498625456679151612747657671269401 : Int) * 1391392265781980285293423558554311535086470565246750893518262493970424801097297221775973792697441 * 1086081450300673192815289 := rfl
  have hBridge15 : (q11EdgeS004G021082F00LogP4 * (q11EdgeS004G021082F00LogY ^ 2)) = N3.frac (385513240019580935151562188029258284508144285768672455413045583470262922790498625456679151612747657671269401) (1511165329957632887134062331376195818553553581132566016217008490384461608673293246695964315840764436372647773176175975449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1511165329957632887134062331376195818553553581132566016217008490384461608673293246695964315840764436372647773176175975449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1511165329957632887134062331376195818553553581132566016217008490384461608673293246695964315840764436372647773176175975449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (385513240019580935151562188029258284508144285768672455413045583470262922790498625456679151612747657671269401 : Int) * 1511165329957632887134062331376195818553553581132566016217008490384461608673293246695964315840764436372647773176175975449 = (385513240019580935151562188029258284508144285768672455413045583470262922790498625456679151612747657671269401 : Int) * 1511165329957632887134062331376195818553553581132566016217008490384461608673293246695964315840764436372647773176175975449 := rfl
  have hBridge19 : (q11EdgeS004G021082F00LogP4 * (q11EdgeS004G021082F00LogY ^ 2)) = q11EdgeS004G021082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082F00LogY ^ 2) 4 q11EdgeS004G021082F00LogP4 q11EdgeS004G021082F00LogP5 q11EdgeS004G021082F00LogP4_exact hBridge19
theorem q11EdgeS004G021082F00LogP6_exact : (q11EdgeS004G021082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G021082F00LogP6 := by
  have hBridge1 : q11EdgeS004G021082F00LogP6 = N3.frac (1268373493635384999172892947713706205259398979993622309469727386565218453548052106364139297870347435580522232454211913166348478481) (1641248633204481269256379936886042062119065469716067032008559840753747443707768919845071919406355030331482891732198212889206760286995798055839761) := rfl
  have hBridge2 : q11EdgeS004G021082F00LogP5 = N3.frac (385513240019580935151562188029258284508144285768672455413045583470262922790498625456679151612747657671269401) (1511165329957632887134062331376195818553553581132566016217008490384461608673293246695964315840764436372647773176175975449) := rfl
  have hBridge3 : q11EdgeS004G021082F00LogY = N3.frac (-57359311509) (1042152316267) := rfl
  have hInt4 : (1042152316267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1042152316267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1086081450300673192815289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-57359311509 : Int) * (-57359311509 : Int) * (1086081450300673192815289 : Int) = (3290090616786499857081 : Int) * 1042152316267 * 1042152316267 := rfl
  have hBridge8 : (q11EdgeS004G021082F00LogY * q11EdgeS004G021082F00LogY) = N3.frac (3290090616786499857081) (1086081450300673192815289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082F00LogY ^ 2) = (q11EdgeS004G021082F00LogY * q11EdgeS004G021082F00LogY) := pow_two q11EdgeS004G021082F00LogY
  have hBridge10 : (q11EdgeS004G021082F00LogY ^ 2) = N3.frac (3290090616786499857081) (1086081450300673192815289) := hBridge9.trans hBridge8
  have hInt11 : (1511165329957632887134062331376195818553553581132566016217008490384461608673293246695964315840764436372647773176175975449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1086081450300673192815289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1641248633204481269256379936886042062119065469716067032008559840753747443707768919845071919406355030331482891732198212889206760286995798055839761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (385513240019580935151562188029258284508144285768672455413045583470262922790498625456679151612747657671269401 : Int) * (3290090616786499857081 : Int) * (1641248633204481269256379936886042062119065469716067032008559840753747443707768919845071919406355030331482891732198212889206760286995798055839761 : Int) = (1268373493635384999172892947713706205259398979993622309469727386565218453548052106364139297870347435580522232454211913166348478481 : Int) * 1511165329957632887134062331376195818553553581132566016217008490384461608673293246695964315840764436372647773176175975449 * 1086081450300673192815289 := rfl
  have hBridge15 : (q11EdgeS004G021082F00LogP5 * (q11EdgeS004G021082F00LogY ^ 2)) = N3.frac (1268373493635384999172892947713706205259398979993622309469727386565218453548052106364139297870347435580522232454211913166348478481) (1641248633204481269256379936886042062119065469716067032008559840753747443707768919845071919406355030331482891732198212889206760286995798055839761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1641248633204481269256379936886042062119065469716067032008559840753747443707768919845071919406355030331482891732198212889206760286995798055839761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1641248633204481269256379936886042062119065469716067032008559840753747443707768919845071919406355030331482891732198212889206760286995798055839761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1268373493635384999172892947713706205259398979993622309469727386565218453548052106364139297870347435580522232454211913166348478481 : Int) * 1641248633204481269256379936886042062119065469716067032008559840753747443707768919845071919406355030331482891732198212889206760286995798055839761 = (1268373493635384999172892947713706205259398979993622309469727386565218453548052106364139297870347435580522232454211913166348478481 : Int) * 1641248633204481269256379936886042062119065469716067032008559840753747443707768919845071919406355030331482891732198212889206760286995798055839761 := rfl
  have hBridge19 : (q11EdgeS004G021082F00LogP5 * (q11EdgeS004G021082F00LogY ^ 2)) = q11EdgeS004G021082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082F00LogY ^ 2) 5 q11EdgeS004G021082F00LogP5 q11EdgeS004G021082F00LogP6 q11EdgeS004G021082F00LogP5_exact hBridge19
def q11EdgeS004G021082F00LogPositive : QI := ⟨((2165215062851 : Rat) / 1099511627776), ((2165215062853 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G021082F00LogPositive_exact : logPos q11EdgeS004G021082F00LogArgument q11EdgeS004G021082F00LogK = q11EdgeS004G021082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G021082F00LogArgument q11EdgeS004G021082F00LogK q11EdgeS004G021082F00LogDown q11EdgeS004G021082F00LogUp q11EdgeS004G021082F00LogY q11EdgeS004G021082F00LogH0 q11EdgeS004G021082F00LogP6 q11EdgeS004G021082F00LogPositive
    q11EdgeS004G021082F00LogDown_exact q11EdgeS004G021082F00LogUp_exact q11EdgeS004G021082F00LogY_exact q11EdgeS004G021082F00LogH0_exact q11EdgeS004G021082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G021082F00LogDown = N3.frac (492396502379) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G021082F00LogUp = N3.frac (984793004759) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G021082F00LogY = N3.frac (-57359311509) (1042152316267) := rfl
  have hBridge7 : q11EdgeS004G021082F00LogH0 = N3.frac (582387207344010656922875567027909925325050226348351498408692462139809909836043833533242769751371104098388831399766183606828) (581798652033688661546613997579835390143118128736037916243548268798017719339217899977946261598694308003469392672827750547865) := rfl
  have hBridge8 : q11EdgeS004G021082F00LogP6 = N3.frac (1268373493635384999172892947713706205259398979993622309469727386565218453548052106364139297870347435580522232454211913166348478481) (1641248633204481269256379936886042062119065469716067032008559840753747443707768919845071919406355030331482891732198212889206760286995798055839761) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (492396502379 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 492396502378 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G021082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1042152316267 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1042152316266 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-57359311509 : Int) * 1 < (0 : Int) * 1042152316267 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57359311508 rfl
  have hBridge16 : q11EdgeS004G021082F00LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G021082F00LogY) = N3.frac (57359311509) (1042152316267) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-57359311509) (1042152316267))
  have hInt18 : (1042152316267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (581798652033688661546613997579835390143118128736037916243548268798017719339217899977946261598694308003469392672827750547865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (606322812817926988746738792168789784090230178492060607449549972022672090187474655154244224742732787508684343846027198346172788001619955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-57359311509 : Int) * (582387207344010656922875567027909925325050226348351498408692462139809909836043833533242769751371104098388831399766183606828 : Int) * (606322812817926988746738792168789784090230178492060607449549972022672090187474655154244224742732787508684343846027198346172788001619955 : Int) = (-33405329244901679795854947037198894703912484014186053145851108729257545328330841363811812137090857639840751565265669035268136431383452 : Int) * 1042152316267 * 581798652033688661546613997579835390143118128736037916243548268798017719339217899977946261598694308003469392672827750547865 := rfl
  have hBridge22 : (q11EdgeS004G021082F00LogY * q11EdgeS004G021082F00LogH0) = N3.frac (-33405329244901679795854947037198894703912484014186053145851108729257545328330841363811812137090857639840751565265669035268136431383452) (606322812817926988746738792168789784090230178492060607449549972022672090187474655154244224742732787508684343846027198346172788001619955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (606322812817926988746738792168789784090230178492060607449549972022672090187474655154244224742732787508684343846027198346172788001619955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (606322812817926988746738792168789784090230178492060607449549972022672090187474655154244224742732787508684343846027198346172788001619955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-33405329244901679795854947037198894703912484014186053145851108729257545328330841363811812137090857639840751565265669035268136431383452 : Int) * (606322812817926988746738792168789784090230178492060607449549972022672090187474655154244224742732787508684343846027198346172788001619955 : Int) = (-66810658489803359591709894074397789407824968028372106291702217458515090656661682727623624274181715279681503130531338070536272862766904 : Int) * 1 * 606322812817926988746738792168789784090230178492060607449549972022672090187474655154244224742732787508684343846027198346172788001619955 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G021082F00LogY * q11EdgeS004G021082F00LogH0)) = N3.frac (-66810658489803359591709894074397789407824968028372106291702217458515090656661682727623624274181715279681503130531338070536272862766904) (606322812817926988746738792168789784090230178492060607449549972022672090187474655154244224742732787508684343846027198346172788001619955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1042152316267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1641248633204481269256379936886042062119065469716067032008559840753747443707768919845071919406355030331482891732198212889206760286995798055839761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1710431064664098041399752447893176006259373177606017600233156667412394561620381574479334363594532442459701936431593551426044799477367700622789582331945692187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (57359311509 : Int) * (1268373493635384999172892947713706205259398979993622309469727386565218453548052106364139297870347435580522232454211913166348478481 : Int) * (1710431064664098041399752447893176006259373177606017600233156667412394561620381574479334363594532442459701936431593551426044799477367700622789582331945692187 : Int) = (72753030331190677032703673936619723576380160243571040882166093771302826821697967069104267373213798851522484984241250706407440913239862137829 : Int) * 1042152316267 * 1641248633204481269256379936886042062119065469716067032008559840753747443707768919845071919406355030331482891732198212889206760286995798055839761 := rfl
  have hBridge32 : ((-q11EdgeS004G021082F00LogY) * q11EdgeS004G021082F00LogP6) = N3.frac (72753030331190677032703673936619723576380160243571040882166093771302826821697967069104267373213798851522484984241250706407440913239862137829) (1710431064664098041399752447893176006259373177606017600233156667412394561620381574479334363594532442459701936431593551426044799477367700622789582331945692187) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1042152316267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1042152316267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1086081450300673192815289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-57359311509 : Int) * (-57359311509 : Int) * (1086081450300673192815289 : Int) = (3290090616786499857081 : Int) * 1042152316267 * 1042152316267 := rfl
  have hBridge37 : (q11EdgeS004G021082F00LogY * q11EdgeS004G021082F00LogY) = N3.frac (3290090616786499857081) (1086081450300673192815289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G021082F00LogY ^ 2) = (q11EdgeS004G021082F00LogY * q11EdgeS004G021082F00LogY) := pow_two q11EdgeS004G021082F00LogY
  have hBridge39 : (q11EdgeS004G021082F00LogY ^ 2) = N3.frac (3290090616786499857081) (1086081450300673192815289) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1086081450300673192815289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1086081450300673192815289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1086081450300673192815289 - (3290090616786499857081 : Int) * 1) * (1086081450300673192815289 : Int) = (1082791359683886692958208 : Int) * 1 * 1086081450300673192815289 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G021082F00LogY ^ 2)) = N3.frac (1082791359683886692958208) (1086081450300673192815289) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1710431064664098041399752447893176006259373177606017600233156667412394561620381574479334363594532442459701936431593551426044799477367700622789582331945692187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1086081450300673192815289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1705249617918134771509167948173067662591691296736530762523895828855960491282499716840152567970705473625549797835326319185419458015841490378450757172974321664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1082791359683886692958208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (72753030331190677032703673936619723576380160243571040882166093771302826821697967069104267373213798851522484984241250706407440913239862137829 : Int) * 1086081450300673192815289 * (1705249617918134771509167948173067662591691296736530762523895828855960491282499716840152567970705473625549797835326319185419458015841490378450757172974321664 : Int) = (72753030331190677032703673936619723576380160243571040882166093771302826821697967069104267373213798851522484984241250706407440913239862137829 : Int) * 1710431064664098041399752447893176006259373177606017600233156667412394561620381574479334363594532442459701936431593551426044799477367700622789582331945692187 * (1082791359683886692958208 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G021082F00LogY) * q11EdgeS004G021082F00LogP6) / ((1 : Rat) - (q11EdgeS004G021082F00LogY ^ 2))) = N3.frac (72753030331190677032703673936619723576380160243571040882166093771302826821697967069104267373213798851522484984241250706407440913239862137829) (1705249617918134771509167948173067662591691296736530762523895828855960491282499716840152567970705473625549797835326319185419458015841490378450757172974321664) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1705249617918134771509167948173067662591691296736530762523895828855960491282499716840152567970705473625549797835326319185419458015841490378450757172974321664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (852624808959067385754583974086533831295845648368265381261947914427980245641249858420076283985352736812774898917663159592709729007920745189225378586487160832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (72753030331190677032703673936619723576380160243571040882166093771302826821697967069104267373213798851522484984241250706407440913239862137829 : Int) * (852624808959067385754583974086533831295845648368265381261947914427980245641249858420076283985352736812774898917663159592709729007920745189225378586487160832 : Int) = (72753030331190677032703673936619723576380160243571040882166093771302826821697967069104267373213798851522484984241250706407440913239862137829 : Int) * 1 * 1705249617918134771509167948173067662591691296736530762523895828855960491282499716840152567970705473625549797835326319185419458015841490378450757172974321664 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G021082F00LogY) * q11EdgeS004G021082F00LogP6) / ((1 : Rat) - (q11EdgeS004G021082F00LogY ^ 2)))) = N3.frac (72753030331190677032703673936619723576380160243571040882166093771302826821697967069104267373213798851522484984241250706407440913239862137829) (852624808959067385754583974086533831295845648368265381261947914427980245641249858420076283985352736812774898917663159592709729007920745189225378586487160832) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS004G021082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS004G021082F00LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G021082F00LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G021082F00LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((984793004759 : Int) * 549755813888 - (492396502379 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS004G021082F00LogUp - q11EdgeS004G021082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (984793004758 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (492396502379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (984793004758 : Int) = (1 : Int) * 1099511627776 * (492396502379 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G021082F00LogUp - q11EdgeS004G021082F00LogDown) / q11EdgeS004G021082F00LogDown) = N3.frac (1) (984793004758) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (606322812817926988746738792168789784090230178492060607449549972022672090187474655154244224742732787508684343846027198346172788001619955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (852624808959067385754583974086533831295845648368265381261947914427980245641249858420076283985352736812774898917663159592709729007920745189225378586487160832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (328260551449240943515514830023315525048900574621782171785849947054772394571881195491729369334360803672918336083300316443193245668049486897851770755797556920320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-66810658489803359591709894074397789407824968028372106291702217458515090656661682727623624274181715279681503130531338070536272862766904 : Int) * 852624808959067385754583974086533831295845648368265381261947914427980245641249858420076283985352736812774898917663159592709729007920745189225378586487160832 - (72753030331190677032703673936619723576380160243571040882166093771302826821697967069104267373213798851522484984241250706407440913239862137829 : Int) * 606322812817926988746738792168789784090230178492060607449549972022672090187474655154244224742732787508684343846027198346172788001619955) * (328260551449240943515514830023315525048900574621782171785849947054772394571881195491729369334360803672918336083300316443193245668049486897851770755797556920320 : Int) = (-36171001873775021841929219563621496175593496917115175317415195448177778087177520357400178813733893209957544637259124319018810682363063560065744042810781838181 : Int) * 606322812817926988746738792168789784090230178492060607449549972022672090187474655154244224742732787508684343846027198346172788001619955 * 852624808959067385754583974086533831295845648368265381261947914427980245641249858420076283985352736812774898917663159592709729007920745189225378586487160832 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G021082F00LogY * q11EdgeS004G021082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G021082F00LogY) * q11EdgeS004G021082F00LogP6) / ((1 : Rat) - (q11EdgeS004G021082F00LogY ^ 2))))) = N3.frac (-36171001873775021841929219563621496175593496917115175317415195448177778087177520357400178813733893209957544637259124319018810682363063560065744042810781838181) (328260551449240943515514830023315525048900574621782171785849947054772394571881195491729369334360803672918336083300316443193245668049486897851770755797556920320) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G021082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (328260551449240943515514830023315525048900574621782171785849947054772394571881195491729369334360803672918336083300316443193245668049486897851770755797556920320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (31305365700649351455260737421351959710016305410555092981896395402409781892002219723866402562557297103206475838022262234038662497334431352410485339717632000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-36171001873775021841929219563621496175593496917115175317415195448177778087177520357400178813733893209957544637259124319018810682363063560065744042810781838181 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 328260551449240943515514830023315525048900574621782171785849947054772394571881195491729369334360803672918336083300316443193245668049486897851770755797556920320) * (31305365700649351455260737421351959710016305410555092981896395402409781892002219723866402562557297103206475838022262234038662497334431352410485339717632000000000000000000000 : Int) = (61648142366839186260695148099197377095258103206106929823139754910480745566236070868315570830371753008304425341575965621253151830592885476911006857396025237828838630855918507 : Int) * 328260551449240943515514830023315525048900574621782171785849947054772394571881195491729369334360803672918336083300316443193245668049486897851770755797556920320 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G021082F00LogY * q11EdgeS004G021082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G021082F00LogY) * q11EdgeS004G021082F00LogP6) / ((1 : Rat) - (q11EdgeS004G021082F00LogY ^ 2))))) + ((q11EdgeS004G021082F00LogK : Rat) * L2.lo)) = N3.frac (61648142366839186260695148099197377095258103206106929823139754910480745566236070868315570830371753008304425341575965621253151830592885476911006857396025237828838630855918507) (31305365700649351455260737421351959710016305410555092981896395402409781892002219723866402562557297103206475838022262234038662497334431352410485339717632000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (606322812817926988746738792168789784090230178492060607449549972022672090187474655154244224742732787508684343846027198346172788001619955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (852624808959067385754583974086533831295845648368265381261947914427980245641249858420076283985352736812774898917663159592709729007920745189225378586487160832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (328260551449240943515514830023315525048900574621782171785849947054772394571881195491729369334360803672918336083300316443193245668049486897851770755797556920320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-66810658489803359591709894074397789407824968028372106291702217458515090656661682727623624274181715279681503130531338070536272862766904 : Int) * 852624808959067385754583974086533831295845648368265381261947914427980245641249858420076283985352736812774898917663159592709729007920745189225378586487160832 + (72753030331190677032703673936619723576380160243571040882166093771302826821697967069104267373213798851522484984241250706407440913239862137829 : Int) * 606322812817926988746738792168789784090230178492060607449549972022672090187474655154244224742732787508684343846027198346172788001619955) * (328260551449240943515514830023315525048900574621782171785849947054772394571881195491729369334360803672918336083300316443193245668049486897851770755797556920320 : Int) = (-36171001873774965822095864546800180993764565719928021504691807898476298819285316454223526106299249999671667262634008646705372816600019626336240848116935709851 : Int) * 606322812817926988746738792168789784090230178492060607449549972022672090187474655154244224742732787508684343846027198346172788001619955 * 852624808959067385754583974086533831295845648368265381261947914427980245641249858420076283985352736812774898917663159592709729007920745189225378586487160832 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G021082F00LogY * q11EdgeS004G021082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G021082F00LogY) * q11EdgeS004G021082F00LogP6) / ((1 : Rat) - (q11EdgeS004G021082F00LogY ^ 2))))) = N3.frac (-36171001873774965822095864546800180993764565719928021504691807898476298819285316454223526106299249999671667262634008646705372816600019626336240848116935709851) (328260551449240943515514830023315525048900574621782171785849947054772394571881195491729369334360803672918336083300316443193245668049486897851770755797556920320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (328260551449240943515514830023315525048900574621782171785849947054772394571881195491729369334360803672918336083300316443193245668049486897851770755797556920320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (984793004758 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (328260551449240943515514830023315525048900574621782171785849947054772394571881195491729369334360803672918336083300316443193245668049486897851770755797556920320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-36171001873774965822095864546800180993764565719928021504691807898476298819285316454223526106299249999671667262634008646705372816600019626336240848116935709851 : Int) * 984793004758 + (1 : Int) * 328260551449240943515514830023315525048900574621782171785849947054772394571881195491729369334360803672918336083300316443193245668049486897851770755797556920320) * (328260551449240943515514830023315525048900574621782171785849947054772394571881195491729369334360803672918336083300316443193245668049486897851770755797556920320 : Int) = (-36171001873441636330656283616344756591970070611503517219285645606681647798516664729693968838751556331720702611623868925386216890017834997698532188693448774811 : Int) * 328260551449240943515514830023315525048900574621782171785849947054772394571881195491729369334360803672918336083300316443193245668049486897851770755797556920320 * 984793004758 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G021082F00LogY * q11EdgeS004G021082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G021082F00LogY) * q11EdgeS004G021082F00LogP6) / ((1 : Rat) - (q11EdgeS004G021082F00LogY ^ 2))))) + ((q11EdgeS004G021082F00LogUp - q11EdgeS004G021082F00LogDown) / q11EdgeS004G021082F00LogDown)) = N3.frac (-36171001873441636330656283616344756591970070611503517219285645606681647798516664729693968838751556331720702611623868925386216890017834997698532188693448774811) (328260551449240943515514830023315525048900574621782171785849947054772394571881195491729369334360803672918336083300316443193245668049486897851770755797556920320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G021082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (328260551449240943515514830023315525048900574621782171785849947054772394571881195491729369334360803672918336083300316443193245668049486897851770755797556920320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (31305365700649351455260737421351959710016305410555092981896395402409781892002219723866402562557297103206475838022262234038662497334431352410485339717632000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-36171001873441636330656283616344756591970070611503517219285645606681647798516664729693968838751556331720702611623868925386216890017834997698532188693448774811 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 328260551449240943515514830023315525048900574621782171785849947054772394571881195491729369334360803672918336083300316443193245668049486897851770755797556920320) * (31305365700649351455260737421351959710016305410555092981896395402409781892002219723866402562557297103206475838022262234038662497334431352410485339717632000000000000000000000 : Int) = (61648142366870980380745360730577883840994222552313747895771233369396596854461092752172394480607690171153091545421784885154990972495344574935069165814440452754943683066477653 : Int) * 328260551449240943515514830023315525048900574621782171785849947054772394571881195491729369334360803672918336083300316443193245668049486897851770755797556920320 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G021082F00LogY * q11EdgeS004G021082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G021082F00LogY) * q11EdgeS004G021082F00LogP6) / ((1 : Rat) - (q11EdgeS004G021082F00LogY ^ 2))))) + ((q11EdgeS004G021082F00LogUp - q11EdgeS004G021082F00LogDown) / q11EdgeS004G021082F00LogDown)) + ((q11EdgeS004G021082F00LogK : Rat) * L2.hi)) = N3.frac (61648142366870980380745360730577883840994222552313747895771233369396596854461092752172394480607690171153091545421784885154990972495344574935069165814440452754943683066477653) (31305365700649351455260737421351959710016305410555092981896395402409781892002219723866402562557297103206475838022262234038662497334431352410485339717632000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (31305365700649351455260737421351959710016305410555092981896395402409781892002219723866402562557297103206475838022262234038662497334431352410485339717632000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2165215062851 : Int) * 31305365700649351455260737421351959710016305410555092981896395402409781892002219723866402562557297103206475838022262234038662497334431352410485339717632000000000000000000000 ≤ (61648142366839186260695148099197377095258103206106929823139754910480745566236070868315570830371753008304425341575965621253151830592885476911006857396025237828838630855918507 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24917846805411085488709296201961213250977824159238936361330384089529232265242337733904622763533737806869350771841779495710305207357268878475356444675063088022137755173650432 rfl
  have hInt115 : (61648142366839186260695148099197377095258103206106929823139754910480745566236070868315570830371753008304425341575965621253151830592885476911006857396025237828838630855918507 : Int) * 1099511627776 < ((2165215062851 : Int)+1) * 31305365700649351455260737421351959710016305410555092981896395402409781892002219723866402562557297103206475838022262234038662497334431352410485339717632000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6387518895238265966551441219390746459038481251316156620566011312880549626759881989961779799023559296337125066180482738328357289977162473935128895042568911977862244826349567 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G021082F00LogY * q11EdgeS004G021082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G021082F00LogY) * q11EdgeS004G021082F00LogP6) / ((1 : Rat) - (q11EdgeS004G021082F00LogY ^ 2))))) + ((q11EdgeS004G021082F00LogK : Rat) * L2.lo))) = N3.frac (2165215062851) 1099511627776 := root129_rdn_cert (2165215062851 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (31305365700649351455260737421351959710016305410555092981896395402409781892002219723866402562557297103206475838022262234038662497334431352410485339717632000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2165215062853 : Int)-1) * 31305365700649351455260737421351959710016305410555092981896395402409781892002219723866402562557297103206475838022262234038662497334431352410485339717632000000000000000000000 < (61648142366870980380745360730577883840994222552313747895771233369396596854461092752172394480607690171153091545421784885154990972495344574935069165814440452754943683066477653 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28570485794876583217545788820678383246224948937215719519481578812159803665878306605927576577564611644658245118828789254955494995720331471244732162604088599631491468758089727 rfl
  have hInt119 : (61648142366870980380745360730577883840994222552313747895771233369396596854461092752172394480607690171153091545421784885154990972495344574935069165814440452754943683066477653 : Int) * 1099511627776 ≤ (2165215062853 : Int) * 31305365700649351455260737421351959710016305410555092981896395402409781892002219723866402562557297103206475838022262234038662497334431352410485339717632000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2734879905772768237714948600673576463791356473339373462414816590249978226123913117938825984992685458548230719193472979083167501614099881165753177113543400368508531241910272 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G021082F00LogY * q11EdgeS004G021082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G021082F00LogY) * q11EdgeS004G021082F00LogP6) / ((1 : Rat) - (q11EdgeS004G021082F00LogY ^ 2))))) + ((q11EdgeS004G021082F00LogUp - q11EdgeS004G021082F00LogDown) / q11EdgeS004G021082F00LogDown)) + ((q11EdgeS004G021082F00LogK : Rat) * L2.hi))) = N3.frac (2165215062853) 1099511627776 := root129_rup_cert (2165215062853 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G021082F00LogPositive.lo = N3.frac (2165215062851) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G021082F00LogPositive.hi = N3.frac (2165215062853) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2165215062851 : Int) * 1099511627776 = (2165215062851 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G021082F00LogY * q11EdgeS004G021082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G021082F00LogY) * q11EdgeS004G021082F00LogP6) / ((1 : Rat) - (q11EdgeS004G021082F00LogY ^ 2))))) + ((q11EdgeS004G021082F00LogK : Rat) * L2.lo))) = q11EdgeS004G021082F00LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2165215062853 : Int) * 1099511627776 = (2165215062853 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G021082F00LogY * q11EdgeS004G021082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G021082F00LogY) * q11EdgeS004G021082F00LogP6) / ((1 : Rat) - (q11EdgeS004G021082F00LogY ^ 2))))) + ((q11EdgeS004G021082F00LogUp - q11EdgeS004G021082F00LogDown) / q11EdgeS004G021082F00LogDown)) + ((q11EdgeS004G021082F00LogK : Rat) * L2.hi))) = q11EdgeS004G021082F00LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G021082F00LogValue : QI := ⟨((2165215062851 : Rat) / 1099511627776), ((2165215062853 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G021082F00LogValue_exact : logI q11EdgeS004G021082F00LogArgument = q11EdgeS004G021082F00LogValue := by
  refine q11LogI082_exact q11EdgeS004G021082F00LogArgument q11EdgeS004G021082F00LogK q11EdgeS004G021082F00LogPositive q11EdgeS004G021082F00LogValue q11EdgeS004G021082F00LogK_exact q11EdgeS004G021082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G021082F00LogArgument = N3.frac (14989745502814867905036900283571896849634521) (2091987782978873614109490186272388025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2091987782978873614109490186272388025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2091987782978873614109490186272388024999999 rfl
  have hInt7 : (0 : Int) * 2091987782978873614109490186272388025000000 < (14989745502814867905036900283571896849634521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14989745502814867905036900283571896849634520 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G021082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G021082F00LogPositive.lo = N3.frac (2165215062851) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G021082F00LogPositive.hi = N3.frac (2165215062853) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G021082F00LogValue.lo = N3.frac (2165215062851) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G021082F00LogValue.hi = N3.frac (2165215062853) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2165215062851 : Int) * 1099511627776 = (2165215062851 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G021082F00LogPositive.lo = q11EdgeS004G021082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2165215062853 : Int) * 1099511627776 = (2165215062853 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G021082F00LogPositive.hi = q11EdgeS004G021082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G021082F00AtanMagnitude : Rat := ((3701690420212505154789 : Rat) / 1134563147525000000000)
def q11EdgeS004G021082F00AtanReduced : Rat := ((1134563147525000000000 : Rat) / 3701690420212505154789)
def q11EdgeS004G021082F00AtanRatio : Rat := ((836562169887494845211 : Rat) / 15941324828375020619156)
def q11EdgeS004G021082F00AtanDown : Rat := ((57699710849 : Rat) / 1099511627776)
def q11EdgeS004G021082F00AtanUp : Rat := ((28849855425 : Rat) / 549755813888)
def q11EdgeS004G021082F00AtanIndex : Nat := 1
theorem q11EdgeS004G021082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G021082F00AtanArgument = q11EdgeS004G021082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS004G021082F00AtanArgument = N3.frac (3701690420212505154789) (1134563147525000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1134563147525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1134563147524999999999 rfl
  have hInt5 : (0 : Int) * 1134563147525000000000 ≤ (3701690420212505154789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3701690420212505154789 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G021082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G021082F00AtanMagnitude = N3.frac (3701690420212505154789) (1134563147525000000000) := rfl
  have hInt8 : (1134563147525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1134563147525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3701690420212505154789 : Int) * 1134563147525000000000 = (3701690420212505154789 : Int) * 1134563147525000000000 := rfl
  have hBridge11 : q11EdgeS004G021082F00AtanArgument = q11EdgeS004G021082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G021082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS004G021082F00AtanMagnitude = q11EdgeS004G021082F00AtanReduced := by
  have hBridge1 : q11EdgeS004G021082F00AtanMagnitude = N3.frac (3701690420212505154789) (1134563147525000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1134563147525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1134563147524999999999 rfl
  have hInt5 : (1 : Int) * 1134563147525000000000 < (3701690420212505154789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2567127272687505154788 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G021082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1134563147525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3701690420212505154789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3701690420212505154789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1134563147525000000000 * (3701690420212505154789 : Int) = (1134563147525000000000 : Int) * 1 * (3701690420212505154789 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G021082F00AtanMagnitude) = N3.frac (1134563147525000000000) (3701690420212505154789) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G021082F00AtanReduced = N3.frac (1134563147525000000000) (3701690420212505154789) := rfl
  have hInt14 : (3701690420212505154789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3701690420212505154789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1134563147525000000000 : Int) * 3701690420212505154789 = (1134563147525000000000 : Int) * 3701690420212505154789 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G021082F00AtanMagnitude) = q11EdgeS004G021082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G021082F00AtanIndex_exact : atIdx q11EdgeS004G021082F00AtanReduced = q11EdgeS004G021082F00AtanIndex := by
  have hBridge1 : q11EdgeS004G021082F00AtanReduced = N3.frac (1134563147525000000000) (3701690420212505154789) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (3701690420212505154789 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3701690420212505154788 rfl
  have hInt12 : (1 : Int) * 3701690420212505154789 ≤ (1134563147525000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5374814759987494845211 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G021082F00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (3701690420212505154789 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3701690420212505154788 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (1134563147525000000000 : Int) * 8 < (3 : Int) * 3701690420212505154789 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2028566080437515464366 rfl
  have hBridge25 : q11EdgeS004G021082F00AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G021082F00AtanIndex]
theorem q11EdgeS004G021082F00AtanRatio_exact : (q11EdgeS004G021082F00AtanReduced - (q11EdgeS004G021082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS004G021082F00AtanReduced * ((q11EdgeS004G021082F00AtanIndex : Rat) / 4)) = q11EdgeS004G021082F00AtanRatio := by
  have hBridge1 : q11EdgeS004G021082F00AtanReduced = N3.frac (1134563147525000000000) (3701690420212505154789) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G021082F00AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G021082F00AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G021082F00AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G021082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3701690420212505154789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14806761680850020619156 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1134563147525000000000 : Int) * 4 - (1 : Int) * 3701690420212505154789) * (14806761680850020619156 : Int) = (836562169887494845211 : Int) * 3701690420212505154789 * 4 := rfl
  have hBridge16 : (q11EdgeS004G021082F00AtanReduced - ((q11EdgeS004G021082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (836562169887494845211) (14806761680850020619156) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3701690420212505154789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3701690420212505154789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1134563147525000000000 : Int) * (1 : Int) * (3701690420212505154789 : Int) = (283640786881250000000 : Int) * 3701690420212505154789 * 4 := rfl
  have hBridge22 : (q11EdgeS004G021082F00AtanReduced * ((q11EdgeS004G021082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (283640786881250000000) (3701690420212505154789) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3701690420212505154789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3701690420212505154789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 3701690420212505154789 + (283640786881250000000 : Int) * 1) * (3701690420212505154789 : Int) = (3985331207093755154789 : Int) * 1 * 3701690420212505154789 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G021082F00AtanReduced * ((q11EdgeS004G021082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (3985331207093755154789) (3701690420212505154789) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (14806761680850020619156 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3701690420212505154789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15941324828375020619156 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3985331207093755154789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (836562169887494845211 : Int) * 3701690420212505154789 * (15941324828375020619156 : Int) = (836562169887494845211 : Int) * 14806761680850020619156 * (3985331207093755154789 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G021082F00AtanReduced - ((q11EdgeS004G021082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G021082F00AtanReduced * ((q11EdgeS004G021082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (836562169887494845211) (15941324828375020619156) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G021082F00AtanRatio = N3.frac (836562169887494845211) (15941324828375020619156) := rfl
  have hInt35 : (15941324828375020619156 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (15941324828375020619156 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (836562169887494845211 : Int) * 15941324828375020619156 = (836562169887494845211 : Int) * 15941324828375020619156 := rfl
  have hBridge38 : ((q11EdgeS004G021082F00AtanReduced - ((q11EdgeS004G021082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G021082F00AtanReduced * ((q11EdgeS004G021082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G021082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G021082F00AtanDown_exact : rdn q11EdgeS004G021082F00AtanRatio = q11EdgeS004G021082F00AtanDown := by
  have hBridge1 : q11EdgeS004G021082F00AtanRatio = N3.frac (836562169887494845211) (15941324828375020619156) := rfl
  have hInt2 : 0 < (15941324828375020619156 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (57699710849 : Int) * 15941324828375020619156 ≤ (836562169887494845211 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1598867785041617757292 rfl
  have hInt4 : (836562169887494845211 : Int) * 1099511627776 < ((57699710849 : Int)+1) * 15941324828375020619156 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14342457043333402861863 rfl
  have hBridge5 : (rdn q11EdgeS004G021082F00AtanRatio) = N3.frac (57699710849) 1099511627776 := root129_rdn_cert (57699710849 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G021082F00AtanDown = N3.frac (57699710849) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (57699710849 : Int) * 1099511627776 = (57699710849 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G021082F00AtanRatio) = q11EdgeS004G021082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G021082F00AtanUp_exact : rup q11EdgeS004G021082F00AtanRatio = q11EdgeS004G021082F00AtanUp := by
  have hBridge1 : q11EdgeS004G021082F00AtanRatio = N3.frac (836562169887494845211) (15941324828375020619156) := rfl
  have hInt2 : 0 < (15941324828375020619156 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((57699710850 : Int)-1) * 15941324828375020619156 < (836562169887494845211 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1598867785041617757291 rfl
  have hInt4 : (836562169887494845211 : Int) * 1099511627776 ≤ (57699710850 : Int) * 15941324828375020619156 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14342457043333402861864 rfl
  have hBridge5 : (rup q11EdgeS004G021082F00AtanRatio) = N3.frac (57699710850) 1099511627776 := root129_rup_cert (57699710850 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G021082F00AtanUp = N3.frac (28849855425) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (57699710850 : Int) * 549755813888 = (28849855425 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G021082F00AtanRatio) = q11EdgeS004G021082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G021082F00AtanH0 : Rat := ((812663261799667311355361529669564735371802059978097206422669970624607190211945186195268894360542106878077304723577761338223 : Rat) / (315 * 2 ^ 400))
def q11EdgeS004G021082F00AtanH1 : Rat := ((223908782077890905141203329069732020976168236142979823204549680417441155617799571011404684732681617 : Rat) / (315 * 2 ^ 320))
def q11EdgeS004G021082F00AtanH2 : Rat := ((111092875882025721451731260435758935361663996235440220119661886113961988463 : Rat) / (315 * 2 ^ 240))
def q11EdgeS004G021082F00AtanH3 : Rat := ((13125404446662751264027607056159035435753310323485 : Rat) / (63 * 2 ^ 160))
def q11EdgeS004G021082F00AtanH4 : Rat := ((1206201882370217913369157 : Rat) / (9 * 2 ^ 80))
def q11EdgeS004G021082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G021082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G021082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G021082F00AtanP1 : Rat := ((3329256632058208300801 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G021082F00AtanP2 : Rat := ((11083949722103564166961748530746139697241601 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G021082F00AtanP3 : Rat := ((36901313121713025873182321207807555940178663332014438180978822401 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G021082F00AtanP4 : Rat := ((122853941442119677323220393960673648025530274008890840230689766080992848002928165043201 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G021082F00AtanP5 : Rat := ((409012299320667699044082846099896561070310985529741122719117783836195710494071307514951610518661616967904001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G021082F00AtanP6 : Rat := ((1361706910106709942660858949117638474922272835599112794412078684628690833807224672853008903473308823204267777492985433652699404801 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G021082F00AtanH6_exact : hsum (-q11EdgeS004G021082F00AtanDown ^ 2) 6 0 = q11EdgeS004G021082F00AtanH6 := by
  have hBridge1 : q11EdgeS004G021082F00AtanDown = N3.frac (57699710849) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57699710849 : Int) * (57699710849 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3329256632058208300801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G021082F00AtanDown * q11EdgeS004G021082F00AtanDown) = N3.frac (3329256632058208300801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082F00AtanDown ^ 2) = (q11EdgeS004G021082F00AtanDown * q11EdgeS004G021082F00AtanDown) := pow_two q11EdgeS004G021082F00AtanDown
  have hBridge8 : (q11EdgeS004G021082F00AtanDown ^ 2) = N3.frac (3329256632058208300801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G021082F00AtanDown ^ 2)) = N3.frac (-3329256632058208300801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3329256632058208300801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G021082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G021082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G021082F00AtanH5_exact : hsum (-q11EdgeS004G021082F00AtanDown ^ 2) 5 1 = q11EdgeS004G021082F00AtanH5 := by
  have hBridge1 : q11EdgeS004G021082F00AtanDown = N3.frac (57699710849) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57699710849 : Int) * (57699710849 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3329256632058208300801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G021082F00AtanDown * q11EdgeS004G021082F00AtanDown) = N3.frac (3329256632058208300801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082F00AtanDown ^ 2) = (q11EdgeS004G021082F00AtanDown * q11EdgeS004G021082F00AtanDown) := pow_two q11EdgeS004G021082F00AtanDown
  have hBridge8 : (q11EdgeS004G021082F00AtanDown ^ 2) = N3.frac (3329256632058208300801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G021082F00AtanDown ^ 2)) = N3.frac (-3329256632058208300801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3329256632058208300801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G021082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G021082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3329256632058208300801 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G021082F00AtanDown ^ 2)) * q11EdgeS004G021082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G021082F00AtanDown ^ 2)) * q11EdgeS004G021082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G021082F00AtanDown ^ 2)) * q11EdgeS004G021082F00AtanH6)) = q11EdgeS004G021082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G021082F00AtanDown ^ 2) 5 0 q11EdgeS004G021082F00AtanH6 q11EdgeS004G021082F00AtanH5 q11EdgeS004G021082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a3731d652fa37317 : q11EdgeS004G021082F00AtanH4 = N3.frac (1206201882370217913369157) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G021082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082F00AtanH4_exact : hsum (-q11EdgeS004G021082F00AtanDown ^ 2) 4 2 = q11EdgeS004G021082F00AtanH4 := by
  have hBridge1 : q11EdgeS004G021082F00AtanDown = N3.frac (57699710849) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57699710849 : Int) * (57699710849 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3329256632058208300801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G021082F00AtanDown * q11EdgeS004G021082F00AtanDown) = N3.frac (3329256632058208300801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082F00AtanDown ^ 2) = (q11EdgeS004G021082F00AtanDown * q11EdgeS004G021082F00AtanDown) := pow_two q11EdgeS004G021082F00AtanDown
  have hBridge8 : (q11EdgeS004G021082F00AtanDown ^ 2) = N3.frac (3329256632058208300801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G021082F00AtanDown ^ 2)) = N3.frac (-3329256632058208300801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3329256632058208300801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G021082F00AtanH4 = N3.frac (1206201882370217913369157) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a3731d652fa37317
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G021082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-3329256632058208300801 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-302659693823473481891 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G021082F00AtanDown ^ 2)) * q11EdgeS004G021082F00AtanH5) = N3.frac (-302659693823473481891) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-302659693823473481891 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1206201882370217913369157 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G021082F00AtanDown ^ 2)) * q11EdgeS004G021082F00AtanH5)) = N3.frac (1206201882370217913369157) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1206201882370217913369157 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1206201882370217913369157 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G021082F00AtanDown ^ 2)) * q11EdgeS004G021082F00AtanH5)) = q11EdgeS004G021082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G021082F00AtanDown ^ 2) 4 1 q11EdgeS004G021082F00AtanH5 q11EdgeS004G021082F00AtanH4 q11EdgeS004G021082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_4d2cb41f75193c3a : q11EdgeS004G021082F00AtanH3 = N3.frac (13125404446662751264027607056159035435753310323485) (((63 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G021082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082F00AtanH3_exact : hsum (-q11EdgeS004G021082F00AtanDown ^ 2) 3 3 = q11EdgeS004G021082F00AtanH3 := by
  have hBridge1 : q11EdgeS004G021082F00AtanDown = N3.frac (57699710849) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57699710849 : Int) * (57699710849 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3329256632058208300801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G021082F00AtanDown * q11EdgeS004G021082F00AtanDown) = N3.frac (3329256632058208300801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082F00AtanDown ^ 2) = (q11EdgeS004G021082F00AtanDown * q11EdgeS004G021082F00AtanDown) := pow_two q11EdgeS004G021082F00AtanDown
  have hBridge8 : (q11EdgeS004G021082F00AtanDown ^ 2) = N3.frac (3329256632058208300801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G021082F00AtanDown ^ 2)) = N3.frac (-3329256632058208300801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3329256632058208300801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G021082F00AtanH3 = N3.frac (13125404446662751264027607056159035435753310323485) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4d2cb41f75193c3a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G021082F00AtanH4 = N3.frac (1206201882370217913369157) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a3731d652fa37317
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-3329256632058208300801 : Int) * (1206201882370217913369157 : Int) * (((9 * 2 ^ 160 : Nat) : Int) : Int) = (-4015755616482142829365205469644534450011794757 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G021082F00AtanDown ^ 2)) * q11EdgeS004G021082F00AtanH4) = N3.frac (-4015755616482142829365205469644534450011794757) (((9 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 160 : Nat) : Int) + (-4015755616482142829365205469644534450011794757 : Int) * 7) * (((63 * 2 ^ 160 : Nat) : Int) : Int) = (13125404446662751264027607056159035435753310323485 : Int) * 7 * ((9 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G021082F00AtanDown ^ 2)) * q11EdgeS004G021082F00AtanH4)) = N3.frac (13125404446662751264027607056159035435753310323485) (((63 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (13125404446662751264027607056159035435753310323485 : Int) * ((63 * 2 ^ 160 : Nat) : Int) = (13125404446662751264027607056159035435753310323485 : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G021082F00AtanDown ^ 2)) * q11EdgeS004G021082F00AtanH4)) = q11EdgeS004G021082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G021082F00AtanDown ^ 2) 3 2 q11EdgeS004G021082F00AtanH4 q11EdgeS004G021082F00AtanH3 q11EdgeS004G021082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e5faa03634acba36 : q11EdgeS004G021082F00AtanH2 = N3.frac (111092875882025721451731260435758935361663996235440220119661886113961988463) (((315 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G021082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082F00AtanH2_exact : hsum (-q11EdgeS004G021082F00AtanDown ^ 2) 2 4 = q11EdgeS004G021082F00AtanH2 := by
  have hBridge1 : q11EdgeS004G021082F00AtanDown = N3.frac (57699710849) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57699710849 : Int) * (57699710849 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3329256632058208300801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G021082F00AtanDown * q11EdgeS004G021082F00AtanDown) = N3.frac (3329256632058208300801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082F00AtanDown ^ 2) = (q11EdgeS004G021082F00AtanDown * q11EdgeS004G021082F00AtanDown) := pow_two q11EdgeS004G021082F00AtanDown
  have hBridge8 : (q11EdgeS004G021082F00AtanDown ^ 2) = N3.frac (3329256632058208300801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G021082F00AtanDown ^ 2)) = N3.frac (-3329256632058208300801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3329256632058208300801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G021082F00AtanH2 = N3.frac (111092875882025721451731260435758935361663996235440220119661886113961988463) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e5faa03634acba36
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G021082F00AtanH3 = N3.frac (13125404446662751264027607056159035435753310323485) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4d2cb41f75193c3a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-3329256632058208300801 : Int) * (13125404446662751264027607056159035435753310323485 : Int) * (((63 * 2 ^ 240 : Nat) : Int) : Int) = (-43697839802498262403296422208986227093497853544754848399860913494611485 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G021082F00AtanDown ^ 2)) * q11EdgeS004G021082F00AtanH3) = N3.frac (-43697839802498262403296422208986227093497853544754848399860913494611485) (((63 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 240 : Nat) : Int) + (-43697839802498262403296422208986227093497853544754848399860913494611485 : Int) * 5) * (((315 * 2 ^ 240 : Nat) : Int) : Int) = (111092875882025721451731260435758935361663996235440220119661886113961988463 : Int) * 5 * ((63 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G021082F00AtanDown ^ 2)) * q11EdgeS004G021082F00AtanH3)) = N3.frac (111092875882025721451731260435758935361663996235440220119661886113961988463) (((315 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (111092875882025721451731260435758935361663996235440220119661886113961988463 : Int) * ((315 * 2 ^ 240 : Nat) : Int) = (111092875882025721451731260435758935361663996235440220119661886113961988463 : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G021082F00AtanDown ^ 2)) * q11EdgeS004G021082F00AtanH3)) = q11EdgeS004G021082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G021082F00AtanDown ^ 2) 2 3 q11EdgeS004G021082F00AtanH3 q11EdgeS004G021082F00AtanH2 q11EdgeS004G021082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_32971ec3e67d2533 : q11EdgeS004G021082F00AtanH1 = N3.frac (223908782077890905141203329069732020976168236142979823204549680417441155617799571011404684732681617) (((315 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G021082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082F00AtanH1_exact : hsum (-q11EdgeS004G021082F00AtanDown ^ 2) 1 5 = q11EdgeS004G021082F00AtanH1 := by
  have hBridge1 : q11EdgeS004G021082F00AtanDown = N3.frac (57699710849) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57699710849 : Int) * (57699710849 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3329256632058208300801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G021082F00AtanDown * q11EdgeS004G021082F00AtanDown) = N3.frac (3329256632058208300801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082F00AtanDown ^ 2) = (q11EdgeS004G021082F00AtanDown * q11EdgeS004G021082F00AtanDown) := pow_two q11EdgeS004G021082F00AtanDown
  have hBridge8 : (q11EdgeS004G021082F00AtanDown ^ 2) = N3.frac (3329256632058208300801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G021082F00AtanDown ^ 2)) = N3.frac (-3329256632058208300801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3329256632058208300801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G021082F00AtanH1 = N3.frac (223908782077890905141203329069732020976168236142979823204549680417441155617799571011404684732681617) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_32971ec3e67d2533
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G021082F00AtanH2 = N3.frac (111092875882025721451731260435758935361663996235440220119661886113961988463) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e5faa03634acba36
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-3329256632058208300801 : Int) * (111092875882025721451731260435758935361663996235440220119661886113961988463 : Int) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (-369856693804653510273950078070951057115738704468717639889688403891915589167686741006334395658863 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G021082F00AtanDown ^ 2)) * q11EdgeS004G021082F00AtanH2) = N3.frac (-369856693804653510273950078070951057115738704468717639889688403891915589167686741006334395658863) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 320 : Nat) : Int) + (-369856693804653510273950078070951057115738704468717639889688403891915589167686741006334395658863 : Int) * 3) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (223908782077890905141203329069732020976168236142979823204549680417441155617799571011404684732681617 : Int) * 3 * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G021082F00AtanDown ^ 2)) * q11EdgeS004G021082F00AtanH2)) = N3.frac (223908782077890905141203329069732020976168236142979823204549680417441155617799571011404684732681617) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (223908782077890905141203329069732020976168236142979823204549680417441155617799571011404684732681617 : Int) * ((315 * 2 ^ 320 : Nat) : Int) = (223908782077890905141203329069732020976168236142979823204549680417441155617799571011404684732681617 : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G021082F00AtanDown ^ 2)) * q11EdgeS004G021082F00AtanH2)) = q11EdgeS004G021082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G021082F00AtanDown ^ 2) 1 4 q11EdgeS004G021082F00AtanH2 q11EdgeS004G021082F00AtanH1 q11EdgeS004G021082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_16bdafd0e16915a6 : q11EdgeS004G021082F00AtanH0 = N3.frac (812663261799667311355361529669564735371802059978097206422669970624607190211945186195268894360542106878077304723577761338223) (((315 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G021082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082F00AtanH0_exact : hsum (-q11EdgeS004G021082F00AtanDown ^ 2) 0 6 = q11EdgeS004G021082F00AtanH0 := by
  have hBridge1 : q11EdgeS004G021082F00AtanDown = N3.frac (57699710849) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57699710849 : Int) * (57699710849 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3329256632058208300801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G021082F00AtanDown * q11EdgeS004G021082F00AtanDown) = N3.frac (3329256632058208300801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082F00AtanDown ^ 2) = (q11EdgeS004G021082F00AtanDown * q11EdgeS004G021082F00AtanDown) := pow_two q11EdgeS004G021082F00AtanDown
  have hBridge8 : (q11EdgeS004G021082F00AtanDown ^ 2) = N3.frac (3329256632058208300801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G021082F00AtanDown ^ 2)) = N3.frac (-3329256632058208300801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3329256632058208300801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G021082F00AtanH0 = N3.frac (812663261799667311355361529669564735371802059978097206422669970624607190211945186195268894360542106878077304723577761338223) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_16bdafd0e16915a6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G021082F00AtanH1 = N3.frac (223908782077890905141203329069732020976168236142979823204549680417441155617799571011404684732681617) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_32971ec3e67d2533
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-3329256632058208300801 : Int) * (223908782077890905141203329069732020976168236142979823204549680417441155617799571011404684732681617 : Int) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (-745449797708894386253009511384005042055264763108200118987726685696810723359790113069391922701310024232194447837699075217 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G021082F00AtanDown ^ 2)) * q11EdgeS004G021082F00AtanH1) = N3.frac (-745449797708894386253009511384005042055264763108200118987726685696810723359790113069391922701310024232194447837699075217) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 400 : Nat) : Int) + (-745449797708894386253009511384005042055264763108200118987726685696810723359790113069391922701310024232194447837699075217 : Int) * 1) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (812663261799667311355361529669564735371802059978097206422669970624607190211945186195268894360542106878077304723577761338223 : Int) * 1 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G021082F00AtanDown ^ 2)) * q11EdgeS004G021082F00AtanH1)) = N3.frac (812663261799667311355361529669564735371802059978097206422669970624607190211945186195268894360542106878077304723577761338223) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (812663261799667311355361529669564735371802059978097206422669970624607190211945186195268894360542106878077304723577761338223 : Int) * ((315 * 2 ^ 400 : Nat) : Int) = (812663261799667311355361529669564735371802059978097206422669970624607190211945186195268894360542106878077304723577761338223 : Int) * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G021082F00AtanDown ^ 2)) * q11EdgeS004G021082F00AtanH1)) = q11EdgeS004G021082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G021082F00AtanDown ^ 2) 0 5 q11EdgeS004G021082F00AtanH1 q11EdgeS004G021082F00AtanH0 q11EdgeS004G021082F00AtanH1_exact hBridge33
theorem q11EdgeS004G021082F00AtanP0_exact : (q11EdgeS004G021082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G021082F00AtanP0 := by
  have hBridge1 : q11EdgeS004G021082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G021082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_134776c4d5c10a0d : q11EdgeS004G021082F00AtanP1 = N3.frac (3329256632058208300801) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G021082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082F00AtanP1_exact : (q11EdgeS004G021082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G021082F00AtanP1 := by
  have hBridge1 : q11EdgeS004G021082F00AtanP1 = N3.frac (3329256632058208300801) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_134776c4d5c10a0d
  have hBridge2 : q11EdgeS004G021082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G021082F00AtanDown = N3.frac (57699710849) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57699710849 : Int) * (57699710849 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3329256632058208300801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G021082F00AtanDown * q11EdgeS004G021082F00AtanDown) = N3.frac (3329256632058208300801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082F00AtanDown ^ 2) = (q11EdgeS004G021082F00AtanDown * q11EdgeS004G021082F00AtanDown) := pow_two q11EdgeS004G021082F00AtanDown
  have hBridge10 : (q11EdgeS004G021082F00AtanDown ^ 2) = N3.frac (3329256632058208300801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3329256632058208300801 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3329256632058208300801 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G021082F00AtanP0 * (q11EdgeS004G021082F00AtanDown ^ 2)) = N3.frac (3329256632058208300801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3329256632058208300801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (3329256632058208300801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G021082F00AtanP0 * (q11EdgeS004G021082F00AtanDown ^ 2)) = q11EdgeS004G021082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082F00AtanDown ^ 2) 0 q11EdgeS004G021082F00AtanP0 q11EdgeS004G021082F00AtanP1 q11EdgeS004G021082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9969353a4c9fc9e8 : q11EdgeS004G021082F00AtanP2 = N3.frac (11083949722103564166961748530746139697241601) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G021082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082F00AtanP2_exact : (q11EdgeS004G021082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G021082F00AtanP2 := by
  have hBridge1 : q11EdgeS004G021082F00AtanP2 = N3.frac (11083949722103564166961748530746139697241601) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9969353a4c9fc9e8
  have hBridge2 : q11EdgeS004G021082F00AtanP1 = N3.frac (3329256632058208300801) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_134776c4d5c10a0d
  have hBridge3 : q11EdgeS004G021082F00AtanDown = N3.frac (57699710849) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57699710849 : Int) * (57699710849 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3329256632058208300801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G021082F00AtanDown * q11EdgeS004G021082F00AtanDown) = N3.frac (3329256632058208300801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082F00AtanDown ^ 2) = (q11EdgeS004G021082F00AtanDown * q11EdgeS004G021082F00AtanDown) := pow_two q11EdgeS004G021082F00AtanDown
  have hBridge10 : (q11EdgeS004G021082F00AtanDown ^ 2) = N3.frac (3329256632058208300801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3329256632058208300801 : Int) * (3329256632058208300801 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (11083949722103564166961748530746139697241601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G021082F00AtanP1 * (q11EdgeS004G021082F00AtanDown ^ 2)) = N3.frac (11083949722103564166961748530746139697241601) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11083949722103564166961748530746139697241601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (11083949722103564166961748530746139697241601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G021082F00AtanP1 * (q11EdgeS004G021082F00AtanDown ^ 2)) = q11EdgeS004G021082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082F00AtanDown ^ 2) 1 q11EdgeS004G021082F00AtanP1 q11EdgeS004G021082F00AtanP2 q11EdgeS004G021082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b7837d52c8645096 : q11EdgeS004G021082F00AtanP3 = N3.frac (36901313121713025873182321207807555940178663332014438180978822401) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G021082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082F00AtanP3_exact : (q11EdgeS004G021082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G021082F00AtanP3 := by
  have hBridge1 : q11EdgeS004G021082F00AtanP3 = N3.frac (36901313121713025873182321207807555940178663332014438180978822401) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b7837d52c8645096
  have hBridge2 : q11EdgeS004G021082F00AtanP2 = N3.frac (11083949722103564166961748530746139697241601) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9969353a4c9fc9e8
  have hBridge3 : q11EdgeS004G021082F00AtanDown = N3.frac (57699710849) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57699710849 : Int) * (57699710849 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3329256632058208300801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G021082F00AtanDown * q11EdgeS004G021082F00AtanDown) = N3.frac (3329256632058208300801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082F00AtanDown ^ 2) = (q11EdgeS004G021082F00AtanDown * q11EdgeS004G021082F00AtanDown) := pow_two q11EdgeS004G021082F00AtanDown
  have hBridge10 : (q11EdgeS004G021082F00AtanDown ^ 2) = N3.frac (3329256632058208300801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11083949722103564166961748530746139697241601 : Int) * (3329256632058208300801 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (36901313121713025873182321207807555940178663332014438180978822401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G021082F00AtanP2 * (q11EdgeS004G021082F00AtanDown ^ 2)) = N3.frac (36901313121713025873182321207807555940178663332014438180978822401) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (36901313121713025873182321207807555940178663332014438180978822401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (36901313121713025873182321207807555940178663332014438180978822401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G021082F00AtanP2 * (q11EdgeS004G021082F00AtanDown ^ 2)) = q11EdgeS004G021082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082F00AtanDown ^ 2) 2 q11EdgeS004G021082F00AtanP2 q11EdgeS004G021082F00AtanP3 q11EdgeS004G021082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_5922c2819d91ffba : q11EdgeS004G021082F00AtanP4 = N3.frac (122853941442119677323220393960673648025530274008890840230689766080992848002928165043201) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G021082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082F00AtanP4_exact : (q11EdgeS004G021082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G021082F00AtanP4 := by
  have hBridge1 : q11EdgeS004G021082F00AtanP4 = N3.frac (122853941442119677323220393960673648025530274008890840230689766080992848002928165043201) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5922c2819d91ffba
  have hBridge2 : q11EdgeS004G021082F00AtanP3 = N3.frac (36901313121713025873182321207807555940178663332014438180978822401) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b7837d52c8645096
  have hBridge3 : q11EdgeS004G021082F00AtanDown = N3.frac (57699710849) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57699710849 : Int) * (57699710849 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3329256632058208300801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G021082F00AtanDown * q11EdgeS004G021082F00AtanDown) = N3.frac (3329256632058208300801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082F00AtanDown ^ 2) = (q11EdgeS004G021082F00AtanDown * q11EdgeS004G021082F00AtanDown) := pow_two q11EdgeS004G021082F00AtanDown
  have hBridge10 : (q11EdgeS004G021082F00AtanDown ^ 2) = N3.frac (3329256632058208300801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (36901313121713025873182321207807555940178663332014438180978822401 : Int) * (3329256632058208300801 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (122853941442119677323220393960673648025530274008890840230689766080992848002928165043201 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G021082F00AtanP3 * (q11EdgeS004G021082F00AtanDown ^ 2)) = N3.frac (122853941442119677323220393960673648025530274008890840230689766080992848002928165043201) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (122853941442119677323220393960673648025530274008890840230689766080992848002928165043201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (122853941442119677323220393960673648025530274008890840230689766080992848002928165043201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G021082F00AtanP3 * (q11EdgeS004G021082F00AtanDown ^ 2)) = q11EdgeS004G021082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082F00AtanDown ^ 2) 3 q11EdgeS004G021082F00AtanP3 q11EdgeS004G021082F00AtanP4 q11EdgeS004G021082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_43971fb249acb972 : q11EdgeS004G021082F00AtanP5 = N3.frac (409012299320667699044082846099896561070310985529741122719117783836195710494071307514951610518661616967904001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G021082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082F00AtanP5_exact : (q11EdgeS004G021082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G021082F00AtanP5 := by
  have hBridge1 : q11EdgeS004G021082F00AtanP5 = N3.frac (409012299320667699044082846099896561070310985529741122719117783836195710494071307514951610518661616967904001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_43971fb249acb972
  have hBridge2 : q11EdgeS004G021082F00AtanP4 = N3.frac (122853941442119677323220393960673648025530274008890840230689766080992848002928165043201) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5922c2819d91ffba
  have hBridge3 : q11EdgeS004G021082F00AtanDown = N3.frac (57699710849) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57699710849 : Int) * (57699710849 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3329256632058208300801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G021082F00AtanDown * q11EdgeS004G021082F00AtanDown) = N3.frac (3329256632058208300801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082F00AtanDown ^ 2) = (q11EdgeS004G021082F00AtanDown * q11EdgeS004G021082F00AtanDown) := pow_two q11EdgeS004G021082F00AtanDown
  have hBridge10 : (q11EdgeS004G021082F00AtanDown ^ 2) = N3.frac (3329256632058208300801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (122853941442119677323220393960673648025530274008890840230689766080992848002928165043201 : Int) * (3329256632058208300801 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (409012299320667699044082846099896561070310985529741122719117783836195710494071307514951610518661616967904001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G021082F00AtanP4 * (q11EdgeS004G021082F00AtanDown ^ 2)) = N3.frac (409012299320667699044082846099896561070310985529741122719117783836195710494071307514951610518661616967904001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (409012299320667699044082846099896561070310985529741122719117783836195710494071307514951610518661616967904001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (409012299320667699044082846099896561070310985529741122719117783836195710494071307514951610518661616967904001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G021082F00AtanP4 * (q11EdgeS004G021082F00AtanDown ^ 2)) = q11EdgeS004G021082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082F00AtanDown ^ 2) 4 q11EdgeS004G021082F00AtanP4 q11EdgeS004G021082F00AtanP5 q11EdgeS004G021082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e0a74871f537c04e : q11EdgeS004G021082F00AtanP6 = N3.frac (1361706910106709942660858949117638474922272835599112794412078684628690833807224672853008903473308823204267777492985433652699404801) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G021082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082F00AtanP6_exact : (q11EdgeS004G021082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G021082F00AtanP6 := by
  have hBridge1 : q11EdgeS004G021082F00AtanP6 = N3.frac (1361706910106709942660858949117638474922272835599112794412078684628690833807224672853008903473308823204267777492985433652699404801) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e0a74871f537c04e
  have hBridge2 : q11EdgeS004G021082F00AtanP5 = N3.frac (409012299320667699044082846099896561070310985529741122719117783836195710494071307514951610518661616967904001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_43971fb249acb972
  have hBridge3 : q11EdgeS004G021082F00AtanDown = N3.frac (57699710849) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57699710849 : Int) * (57699710849 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3329256632058208300801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G021082F00AtanDown * q11EdgeS004G021082F00AtanDown) = N3.frac (3329256632058208300801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082F00AtanDown ^ 2) = (q11EdgeS004G021082F00AtanDown * q11EdgeS004G021082F00AtanDown) := pow_two q11EdgeS004G021082F00AtanDown
  have hBridge10 : (q11EdgeS004G021082F00AtanDown ^ 2) = N3.frac (3329256632058208300801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (409012299320667699044082846099896561070310985529741122719117783836195710494071307514951610518661616967904001 : Int) * (3329256632058208300801 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1361706910106709942660858949117638474922272835599112794412078684628690833807224672853008903473308823204267777492985433652699404801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G021082F00AtanP5 * (q11EdgeS004G021082F00AtanDown ^ 2)) = N3.frac (1361706910106709942660858949117638474922272835599112794412078684628690833807224672853008903473308823204267777492985433652699404801) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1361706910106709942660858949117638474922272835599112794412078684628690833807224672853008903473308823204267777492985433652699404801 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1361706910106709942660858949117638474922272835599112794412078684628690833807224672853008903473308823204267777492985433652699404801 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G021082F00AtanP5 * (q11EdgeS004G021082F00AtanDown ^ 2)) = q11EdgeS004G021082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082F00AtanDown ^ 2) 5 q11EdgeS004G021082F00AtanP5 q11EdgeS004G021082F00AtanP6 q11EdgeS004G021082F00AtanP5_exact hBridge19
def q11EdgeS004G021082F00AtanSeries : QI := ⟨((736931751849684567133088614051875744435004972063410980742194131051107123192876476533796474936762278613262943025098497853464283383085001733236870782963750876741 : Rat) / (4095 * 2 ^ 520)), ((736931751862468176945792436012095023625314539544350014037869817206232179605935899154648300410108713507565116967454648681435270695113539137310169870517512358331 : Rat) / (4095 * 2 ^ 520))⟩
def q11EdgeS004G021082F00AtanShifted : QI := ⟨((398661783596739907509054358356355702627902799475782653141953128504499651326209610595616451641293348506785484160027610547563124111318319246168456265779835502484328024640000309 : Rat) / (390529632568359375 * 2 ^ 520)), ((398661783597959047546668719964713525615760661114154820588127180143027701945766967476397303464085386129975797086402504425603725432269461702007166443050019174245124633169293003 : Rat) / (390529632568359375 * 2 ^ 520))⟩
def q11EdgeS004G021082F00AtanPositive : QI := ⟨((1706917578080267946087237518932140879559642321970565775583489395009028402980115000942566873599540736732449368913402322338962566882251637880456812827733157566071686251571253557 : Rat) / (390529632568359375 * 2 ^ 520)), ((1706917578081487086131554147810166053026352189513192452293827021236829628756139396899524559370471345506763177353814504978769608688953959581686895337781041580109173020339793611 : Rat) / (390529632568359375 * 2 ^ 520))⟩
def q11EdgeS004G021082F00AtanValue : QI := ⟨((1400105105661 : Rat) / 1099511627776), ((1400105105663 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_99ed680e51bc6748 : q11EdgeS004G021082F00AtanSeries.lo = N3.frac (736931751849684567133088614051875744435004972063410980742194131051107123192876476533796474936762278613262943025098497853464283383085001733236870782963750876741) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G021082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d220f18678ccc7b6 : q11EdgeS004G021082F00AtanSeries.hi = N3.frac (736931751862468176945792436012095023625314539544350014037869817206232179605935899154648300410108713507565116967454648681435270695113539137310169870517512358331) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G021082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082F00AtanSeries_exact : atser q11EdgeS004G021082F00AtanRatio = q11EdgeS004G021082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G021082F00AtanRatio q11EdgeS004G021082F00AtanDown q11EdgeS004G021082F00AtanUp q11EdgeS004G021082F00AtanH0 q11EdgeS004G021082F00AtanP6 q11EdgeS004G021082F00AtanSeries
    q11EdgeS004G021082F00AtanDown_exact q11EdgeS004G021082F00AtanUp_exact q11EdgeS004G021082F00AtanH0_exact q11EdgeS004G021082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G021082F00AtanDown = N3.frac (57699710849) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G021082F00AtanUp = N3.frac (28849855425) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G021082F00AtanH0 = N3.frac (812663261799667311355361529669564735371802059978097206422669970624607190211945186195268894360542106878077304723577761338223) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_16bdafd0e16915a6
  have hBridge7 : q11EdgeS004G021082F00AtanP6 = N3.frac (1361706910106709942660858949117638474922272835599112794412078684628690833807224672853008903473308823204267777492985433652699404801) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e0a74871f537c04e
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (57699710849 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 57699710849 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G021082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (57699710849 : Int) * (812663261799667311355361529669564735371802059978097206422669970624607190211945186195268894360542106878077304723577761338223 : Int) * (((315 * 2 ^ 440 : Nat) : Int) : Int) = (46890435223445991229601614547792219746640181368798764083802722983595158799435580269304481656407206321754314579619698701982198391481327 : Int) * 1099511627776 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G021082F00AtanDown * q11EdgeS004G021082F00AtanH0) = N3.frac (46890435223445991229601614547792219746640181368798764083802722983595158799435580269304481656407206321754314579619698701982198391481327) (((315 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (57699710849 : Int) * (1361706910106709942660858949117638474922272835599112794412078684628690833807224672853008903473308823204267777492985433652699404801 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (78570094974242399426244931034061743688732480363956121918513323056111722040093577430797233610032470888166712424113129647529629545332102386049 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G021082F00AtanDown * q11EdgeS004G021082F00AtanP6) = N3.frac (78570094974242399426244931034061743688732480363956121918513323056111722040093577430797233610032470888166712424113129647529629545332102386049) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (78570094974242399426244931034061743688732480363956121918513323056111722040093577430797233610032470888166712424113129647529629545332102386049 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (78570094974242399426244931034061743688732480363956121918513323056111722040093577430797233610032470888166712424113129647529629545332102386049 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G021082F00AtanDown * q11EdgeS004G021082F00AtanP6) / (13 : Rat)) = N3.frac (78570094974242399426244931034061743688732480363956121918513323056111722040093577430797233610032470888166712424113129647529629545332102386049) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : ((46890435223445991229601614547792219746640181368798764083802722983595158799435580269304481656407206321754314579619698701982198391481327 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (78570094974242399426244931034061743688732480363956121918513323056111722040093577430797233610032470888166712424113129647529629545332102386049 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (736931751849684567133088614051875744435004972063410980742194131051107123192876476533796474936762278613262943025098497853464283383085001733236870782963750876741 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G021082F00AtanDown * q11EdgeS004G021082F00AtanH0) - ((q11EdgeS004G021082F00AtanDown * q11EdgeS004G021082F00AtanP6) / (13 : Rat))) = N3.frac (736931751849684567133088614051875744435004972063410980742194131051107123192876476533796474936762278613262943025098497853464283383085001733236870782963750876741) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt37 : ((46890435223445991229601614547792219746640181368798764083802722983595158799435580269304481656407206321754314579619698701982198391481327 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (78570094974242399426244931034061743688732480363956121918513323056111722040093577430797233610032470888166712424113129647529629545332102386049 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (736931751849684616632248447824587382969311523522309504643656760343463931856270001884181360195716060015520117345555157398493110574356679676903484342188254087611 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G021082F00AtanDown * q11EdgeS004G021082F00AtanH0) + ((q11EdgeS004G021082F00AtanDown * q11EdgeS004G021082F00AtanP6) / (13 : Rat))) = N3.frac (736931751849684616632248447824587382969311523522309504643656760343463931856270001884181360195716060015520117345555157398493110574356679676903484342188254087611) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((28849855425 : Int) * 1099511627776 - (57699710849 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G021082F00AtanUp - q11EdgeS004G021082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt47 : ((736931751849684616632248447824587382969311523522309504643656760343463931856270001884181360195716060015520117345555157398493110574356679676903484342188254087611 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 520 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (736931751862468176945792436012095023625314539544350014037869817206232179605935899154648300410108713507565116967454648681435270695113539137310169870517512358331 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G021082F00AtanDown * q11EdgeS004G021082F00AtanH0) + ((q11EdgeS004G021082F00AtanDown * q11EdgeS004G021082F00AtanP6) / (13 : Rat))) + (q11EdgeS004G021082F00AtanUp - q11EdgeS004G021082F00AtanDown)) = N3.frac (736931751862468176945792436012095023625314539544350014037869817206232179605935899154648300410108713507565116967454648681435270695113539137310169870517512358331) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G021082F00AtanSeries.lo = N3.frac (736931751849684567133088614051875744435004972063410980742194131051107123192876476533796474936762278613262943025098497853464283383085001733236870782963750876741) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_99ed680e51bc6748
  have hBridge52 : q11EdgeS004G021082F00AtanSeries.hi = N3.frac (736931751862468176945792436012095023625314539544350014037869817206232179605935899154648300410108713507565116967454648681435270695113539137310169870517512358331) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d220f18678ccc7b6
  have hInt53 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt54 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (736931751849684567133088614051875744435004972063410980742194131051107123192876476533796474936762278613262943025098497853464283383085001733236870782963750876741 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (736931751849684567133088614051875744435004972063410980742194131051107123192876476533796474936762278613262943025098497853464283383085001733236870782963750876741 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G021082F00AtanDown * q11EdgeS004G021082F00AtanH0) - ((q11EdgeS004G021082F00AtanDown * q11EdgeS004G021082F00AtanP6) / (13 : Rat))) = q11EdgeS004G021082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt58 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (736931751862468176945792436012095023625314539544350014037869817206232179605935899154648300410108713507565116967454648681435270695113539137310169870517512358331 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (736931751862468176945792436012095023625314539544350014037869817206232179605935899154648300410108713507565116967454648681435270695113539137310169870517512358331 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G021082F00AtanDown * q11EdgeS004G021082F00AtanH0) + ((q11EdgeS004G021082F00AtanDown * q11EdgeS004G021082F00AtanP6) / (13 : Rat))) + (q11EdgeS004G021082F00AtanUp - q11EdgeS004G021082F00AtanDown)) = q11EdgeS004G021082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_b6ab7eed6f1a153b : q11EdgeS004G021082F00AtanShifted.lo = N3.frac (398661783596739907509054358356355702627902799475782653141953128504499651326209610595616451641293348506785484160027610547563124111318319246168456265779835502484328024640000309) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G021082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d6fcd07dd665da5e : q11EdgeS004G021082F00AtanShifted.hi = N3.frac (398661783597959047546668719964713525615760661114154820588127180143027701945766967476397303464085386129975797086402504425603725432269461702007166443050019174245124633169293003) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G021082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082F00AtanShifted_exact : atanS q11EdgeS004G021082F00AtanReduced = q11EdgeS004G021082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G021082F00AtanReduced q11EdgeS004G021082F00AtanRatio q11EdgeS004G021082F00AtanIndex q11EdgeS004G021082F00AtanSeries q11EdgeS004G021082F00AtanShifted
    q11EdgeS004G021082F00AtanIndex_exact q11EdgeS004G021082F00AtanRatio_exact q11EdgeS004G021082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G021082F00AtanSeries.lo = N3.frac (736931751849684567133088614051875744435004972063410980742194131051107123192876476533796474936762278613262943025098497853464283383085001733236870782963750876741) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_99ed680e51bc6748
  have hBridge9 : q11EdgeS004G021082F00AtanSeries.hi = N3.frac (736931751862468176945792436012095023625314539544350014037869817206232179605935899154648300410108713507565116967454648681435270695113539137310169870517512358331) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d220f18678ccc7b6
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt12 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt13 : ((244978663126864154172 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (736931751849684567133088614051875744435004972063410980742194131051107123192876476533796474936762278613262943025098497853464283383085001733236870782963750876741 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) = (398661783596739907509054358356355702627902799475782653141953128504499651326209610595616451641293348506785484160027610547563124111318319246168456265779835502484328024640000309 : Int) * 1000000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G021082F00AtanSeries.lo) = N3.frac (398661783596739907509054358356355702627902799475782653141953128504499651326209610595616451641293348506785484160027610547563124111318319246168456265779835502484328024640000309) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt17 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt18 : ((244978663126864154174 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (736931751862468176945792436012095023625314539544350014037869817206232179605935899154648300410108713507565116967454648681435270695113539137310169870517512358331 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) = (398661783597959047546668719964713525615760661114154820588127180143027701945766967476397303464085386129975797086402504425603725432269461702007166443050019174245124633169293003 : Int) * 1000000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G021082F00AtanSeries.hi) = N3.frac (398661783597959047546668719964713525615760661114154820588127180143027701945766967476397303464085386129975797086402504425603725432269461702007166443050019174245124633169293003) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G021082F00AtanShifted.lo = N3.frac (398661783596739907509054358356355702627902799475782653141953128504499651326209610595616451641293348506785484160027610547563124111318319246168456265779835502484328024640000309) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b6ab7eed6f1a153b
  have hBridge21 : q11EdgeS004G021082F00AtanShifted.hi = N3.frac (398661783597959047546668719964713525615760661114154820588127180143027701945766967476397303464085386129975797086402504425603725432269461702007166443050019174245124633169293003) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d6fcd07dd665da5e
  have hInt22 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt23 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt24 : (398661783596739907509054358356355702627902799475782653141953128504499651326209610595616451641293348506785484160027610547563124111318319246168456265779835502484328024640000309 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (398661783596739907509054358356355702627902799475782653141953128504499651326209610595616451641293348506785484160027610547563124111318319246168456265779835502484328024640000309 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G021082F00AtanSeries.lo) = q11EdgeS004G021082F00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt27 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt28 : (398661783597959047546668719964713525615760661114154820588127180143027701945766967476397303464085386129975797086402504425603725432269461702007166443050019174245124633169293003 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (398661783597959047546668719964713525615760661114154820588127180143027701945766967476397303464085386129975797086402504425603725432269461702007166443050019174245124633169293003 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G021082F00AtanSeries.hi) = q11EdgeS004G021082F00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G021082F00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_328e90543b800510 : q11EdgeS004G021082F00AtanPositive.lo = N3.frac (1706917578080267946087237518932140879559642321970565775583489395009028402980115000942566873599540736732449368913402322338962566882251637880456812827733157566071686251571253557) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G021082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1347f337e8702918 : q11EdgeS004G021082F00AtanPositive.hi = N3.frac (1706917578081487086131554147810166053026352189513192452293827021236829628756139396899524559370471345506763177353814504978769608688953959581686895337781041580109173020339793611) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G021082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082F00AtanPositive_exact : atanP q11EdgeS004G021082F00AtanMagnitude = q11EdgeS004G021082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G021082F00AtanMagnitude q11EdgeS004G021082F00AtanReduced q11EdgeS004G021082F00AtanShifted q11EdgeS004G021082F00AtanPositive
    q11EdgeS004G021082F00AtanReduced_exact q11EdgeS004G021082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G021082F00AtanMagnitude = N3.frac (3701690420212505154789) (1134563147525000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1134563147525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1134563147524999999999 rfl
  have hInt7 : (1 : Int) * 1134563147525000000000 < (3701690420212505154789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2567127272687505154788 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G021082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G021082F00AtanShifted.lo = N3.frac (398661783596739907509054358356355702627902799475782653141953128504499651326209610595616451641293348506785484160027610547563124111318319246168456265779835502484328024640000309) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b6ab7eed6f1a153b
  have hBridge24 : q11EdgeS004G021082F00AtanShifted.hi = N3.frac (398661783597959047546668719964713525615760661114154820588127180143027701945766967476397303464085386129975797086402504425603725432269461702007166443050019174245124633169293003) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d6fcd07dd665da5e
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt32 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt33 : ((157079632679489661923 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) - (398661783597959047546668719964713525615760661114154820588127180143027701945766967476397303464085386129975797086402504425603725432269461702007166443050019174245124633169293003 : Int) * 100000000000000000000) * (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) = (1706917578080267946087237518932140879559642321970565775583489395009028402980115000942566873599540736732449368913402322338962566882251637880456812827733157566071686251571253557 : Int) * 100000000000000000000 * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G021082F00AtanShifted.hi) = N3.frac (1706917578080267946087237518932140879559642321970565775583489395009028402980115000942566873599540736732449368913402322338962566882251637880456812827733157566071686251571253557) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt42 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt43 : ((314159265358979323847 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) - (398661783596739907509054358356355702627902799475782653141953128504499651326209610595616451641293348506785484160027610547563124111318319246168456265779835502484328024640000309 : Int) * 200000000000000000000) * (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) = (1706917578081487086131554147810166053026352189513192452293827021236829628756139396899524559370471345506763177353814504978769608688953959581686895337781041580109173020339793611 : Int) * 200000000000000000000 * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G021082F00AtanShifted.lo) = N3.frac (1706917578081487086131554147810166053026352189513192452293827021236829628756139396899524559370471345506763177353814504978769608688953959581686895337781041580109173020339793611) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G021082F00AtanPositive.lo = N3.frac (1706917578080267946087237518932140879559642321970565775583489395009028402980115000942566873599540736732449368913402322338962566882251637880456812827733157566071686251571253557) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_328e90543b800510
  have hBridge46 : q11EdgeS004G021082F00AtanPositive.hi = N3.frac (1706917578081487086131554147810166053026352189513192452293827021236829628756139396899524559370471345506763177353814504978769608688953959581686895337781041580109173020339793611) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1347f337e8702918
  have hInt47 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt48 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt49 : (1706917578080267946087237518932140879559642321970565775583489395009028402980115000942566873599540736732449368913402322338962566882251637880456812827733157566071686251571253557 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (1706917578080267946087237518932140879559642321970565775583489395009028402980115000942566873599540736732449368913402322338962566882251637880456812827733157566071686251571253557 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G021082F00AtanShifted.hi) = q11EdgeS004G021082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt52 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt53 : (1706917578081487086131554147810166053026352189513192452293827021236829628756139396899524559370471345506763177353814504978769608688953959581686895337781041580109173020339793611 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (1706917578081487086131554147810166053026352189513192452293827021236829628756139396899524559370471345506763177353814504978769608688953959581686895337781041580109173020339793611 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G021082F00AtanShifted.lo) = q11EdgeS004G021082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G021082F00AtanValue_exact : atanI q11EdgeS004G021082F00AtanArgument = q11EdgeS004G021082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G021082F00AtanArgument q11EdgeS004G021082F00AtanMagnitude q11EdgeS004G021082F00AtanPositive q11EdgeS004G021082F00AtanValue
    q11EdgeS004G021082F00AtanMagnitude_exact q11EdgeS004G021082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G021082F00AtanArgument = N3.frac (3701690420212505154789) (1134563147525000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1134563147525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1134563147524999999999 rfl
  have hInt7 : (0 : Int) * 1134563147525000000000 ≤ (3701690420212505154789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3701690420212505154789 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G021082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G021082F00AtanPositive.lo = N3.frac (1706917578080267946087237518932140879559642321970565775583489395009028402980115000942566873599540736732449368913402322338962566882251637880456812827733157566071686251571253557) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_328e90543b800510
  have hBridge10 : q11EdgeS004G021082F00AtanPositive.hi = N3.frac (1706917578081487086131554147810166053026352189513192452293827021236829628756139396899524559370471345506763177353814504978769608688953959581686895337781041580109173020339793611) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1347f337e8702918
  have hInt11 : 0 < ((390529632568359375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt12 : (1400105105661 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) ≤ (1706917578080267946087237518932140879559642321970565775583489395009028402980115000942566873599540736732449368913402322338962566882251637880456812827733157566071686251571253557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1329442085613400028606727221685703285842347943829550253533885001082742883371860370998737713323678352174323352483858083532929420402944350863752349256709028370268836105899999232 rfl
  have hInt13 : (1706917578080267946087237518932140879559642321970565775583489395009028402980115000942566873599540736732449368913402322338962566882251637880456812827733157566071686251571253557 : Int) * 1099511627776 < ((1400105105661 : Int)+1) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 11011368320070067163673959165198566990366974025084777759522814152623906255853859225961389483779400178964744666377765545345046152595717591585682791140443629731163894100000767 rfl
  have hBridge14 : (rdn q11EdgeS004G021082F00AtanPositive.lo) = N3.frac (1400105105661) 1099511627776 := root129_rdn_cert (1400105105661 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((390529632568359375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt16 : ((1400105105663 : Int)-1) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) < (1706917578081487086131554147810166053026352189513192452293827021236829628756139396899524559370471345506763177353814504978769608688953959581686895337781041580109173020339793611 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1329447286293411328058673075521732841924439402439547482510073524212048486265844455523865726304624335572482090008871465889208634245301844529951145187665467383028829858494939135 rfl
  have hInt17 : (1706917578081487086131554147810166053026352189513192452293827021236829628756139396899524559370471345506763177353814504978769608688953959581686895337781041580109173020339793611 : Int) * 1099511627776 ≤ (1400105105663 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 11006167640058767711728105329169010908275515415087548783334291023318303361869774700833376502833416780806007141364383189065832310238223925386886860184004616971170141505060864 rfl
  have hBridge18 : (rup q11EdgeS004G021082F00AtanPositive.hi) = N3.frac (1400105105663) 1099511627776 := root129_rup_cert (1400105105663 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G021082F00AtanValue.lo = N3.frac (1400105105661) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G021082F00AtanValue.hi = N3.frac (1400105105663) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1400105105661 : Int) * 1099511627776 = (1400105105661 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G021082F00AtanPositive.lo) = q11EdgeS004G021082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1400105105663 : Int) * 1099511627776 = (1400105105663 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G021082F00AtanPositive.hi) = q11EdgeS004G021082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G021082F00 : EV := ⟨⟨((263752244977 : Rat) / 274877906944), ((1055008979913 : Rat) / 1099511627776)⟩, ⟨((2165215062851 : Rat) / 2199023255552), ((2165215062853 : Rat) / 2199023255552)⟩, ⟨((1400105105661 : Rat) / 1099511627776), ((1400105105663 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G021082F00AtU_exact : edge q11EdgeS004G021082F00U q11EdgeS004G021082Y = q11EdgeS004G021082F00 := by
  refine q11Edge082_exact q11EdgeS004G021082F00U q11EdgeS004G021082Y q11EdgeS004G021082F00LogArgument q11EdgeS004G021082F00AtanArgument q11EdgeS004G021082F00LogValue q11EdgeS004G021082F00AtanValue q11EdgeS004G021082F00
    q11EdgeS004G021082F00LogArgument_exact q11EdgeS004G021082F00AtanArgument_exact q11EdgeS004G021082F00LogValue_exact q11EdgeS004G021082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G021082F00U = N3.frac (3701690420212505154789) (1446370555210134805000) := rfl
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
  have hInt18 : (0 : Int) * 1446370555210134805000 ≤ (3701690420212505154789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3701690420212505154789 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G021082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (289274111042026961 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 289274111042026960 rfl
  have hInt22 : (0 : Int) * 289274111042026961 ≤ (226912629505000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 226912629505000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G021082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G021082F00LogValue.lo = N3.frac (2165215062851) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G021082F00LogValue.hi = N3.frac (2165215062853) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2165215062851 : Int) * (2199023255552 : Int) = (2165215062851 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082F00LogValue.lo) = N3.frac (2165215062851) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2165215062853 : Int) * (2199023255552 : Int) = (2165215062853 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082F00LogValue.hi) = N3.frac (2165215062853) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G021082F00AtanValue.lo = N3.frac (1400105105661) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G021082F00AtanValue.hi = N3.frac (1400105105663) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2165215062851 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-33808192701 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082F00LogValue.lo) - (1 : Rat)) = N3.frac (-33808192701) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1446370555210134805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (3180602487052744394355884687360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3701690420212505154789 : Int) * (-33808192701 : Int) * (3180602487052744394355884687360000 : Int) = (-125147463045990039643062344995089 : Int) * 1446370555210134805000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G021082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082F00LogValue.lo) - (1 : Rat))) = N3.frac (-125147463045990039643062344995089) (3180602487052744394355884687360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (289274111042026961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4969691386019913116181069824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (226912629505000000 : Int) * (1400105105661 : Int) * (4969691386019913116181069824 : Int) = (4964086423576771423871953125 : Int) * 289274111042026961 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G021082Y * q11EdgeS004G021082F00AtanValue.lo) = N3.frac (4964086423576771423871953125) (4969691386019913116181069824) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (3180602487052744394355884687360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4969691386019913116181069824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (3180602487052744394355884687360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-125147463045990039643062344995089 : Int) * 4969691386019913116181069824 + (4964086423576771423871953125 : Int) * 3180602487052744394355884687360000) * (3180602487052744394355884687360000 : Int) = (3051867848043143671634987655004911 : Int) * 3180602487052744394355884687360000 * 4969691386019913116181069824 := rfl
  have hBridge57 : ((q11EdgeS004G021082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G021082Y * q11EdgeS004G021082F00AtanValue.lo)) = N3.frac (3051867848043143671634987655004911) (3180602487052744394355884687360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2165215062853 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-33808192699 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082F00LogValue.hi) - (1 : Rat)) = N3.frac (-33808192699) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1446370555210134805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (3180602487052744394355884687360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3701690420212505154789 : Int) * (-33808192699 : Int) * (3180602487052744394355884687360000 : Int) = (-125147463038586658802637334685511 : Int) * 1446370555210134805000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G021082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082F00LogValue.hi) - (1 : Rat))) = N3.frac (-125147463038586658802637334685511) (3180602487052744394355884687360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (289274111042026961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4969691386019913116181069824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (226912629505000000 : Int) * (1400105105663 : Int) * (4969691386019913116181069824 : Int) = (4964086423583862443543984375 : Int) * 289274111042026961 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G021082Y * q11EdgeS004G021082F00AtanValue.hi) = N3.frac (4964086423583862443543984375) (4969691386019913116181069824) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (3180602487052744394355884687360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4969691386019913116181069824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (3180602487052744394355884687360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-125147463038586658802637334685511 : Int) * 4969691386019913116181069824 + (4964086423583862443543984375 : Int) * 3180602487052744394355884687360000) * (3180602487052744394355884687360000 : Int) = (3051867848055085305065512665314489 : Int) * 3180602487052744394355884687360000 * 4969691386019913116181069824 := rfl
  have hBridge77 : ((q11EdgeS004G021082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G021082Y * q11EdgeS004G021082F00AtanValue.hi)) = N3.frac (3051867848055085305065512665314489) (3180602487052744394355884687360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (3180602487052744394355884687360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1055008979908 : Int) * 3180602487052744394355884687360000 ≤ (3051867848043143671634987655004911 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 791473794351339139563705321127936 rfl
  have hInt80 : (3051867848043143671634987655004911 : Int) * 1099511627776 < ((1055008979908 : Int)+1) * 3180602487052744394355884687360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2389128692701405254792179366232063 rfl
  have hBridge81 : (rdn ((q11EdgeS004G021082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G021082Y * q11EdgeS004G021082F00AtanValue.lo))) = N3.frac (1055008979908) 1099511627776 := root129_rdn_cert (1055008979908 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (3180602487052744394355884687360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1055008979913 : Int)-1) * 3180602487052744394355884687360000 < (3051867848055085305065512665314489 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1199028657641214653903455035326463 rfl
  have hInt84 : (3051867848055085305065512665314489 : Int) * 1099511627776 ≤ (1055008979913 : Int) * 3180602487052744394355884687360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1981573829411529740452429652033536 rfl
  have hBridge85 : (rup ((q11EdgeS004G021082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G021082Y * q11EdgeS004G021082F00AtanValue.hi))) = N3.frac (1055008979913) 1099511627776 := root129_rup_cert (1055008979913 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G021082F00.g.lo = N3.frac (263752244977) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1055008979908 : Int) * 274877906944 = (263752244977 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G021082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G021082Y * q11EdgeS004G021082F00AtanValue.lo))) = q11EdgeS004G021082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G021082F00.g.hi = N3.frac (1055008979913) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1055008979913 : Int) * 1099511627776 = (1055008979913 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G021082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G021082Y * q11EdgeS004G021082F00AtanValue.hi))) = q11EdgeS004G021082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G021082F00.l.lo = N3.frac (2165215062851) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2165215062851 : Int) * 2199023255552 = (2165215062851 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082F00LogValue.lo) = q11EdgeS004G021082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G021082F00.l.hi = N3.frac (2165215062853) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2165215062853 : Int) * 2199023255552 = (2165215062853 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082F00LogValue.hi) = q11EdgeS004G021082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G021082F00.a.lo = N3.frac (1400105105661) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1400105105661 : Int) * 1099511627776 = (1400105105661 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G021082F00AtanValue.lo = q11EdgeS004G021082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G021082F00.a.hi = N3.frac (1400105105663) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1400105105663 : Int) * 1099511627776 = (1400105105663 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G021082F00AtanValue.hi = q11EdgeS004G021082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G021082F00_exact : edge (q11EdgeS004G021082X + frequencyEdge 0) q11EdgeS004G021082Y = q11EdgeS004G021082F00 := by
  rw [q11EdgeS004G021082F00U_exact]
  exact q11EdgeS004G021082F00AtU_exact

end Li2Lean.P0.Q11Data
end
