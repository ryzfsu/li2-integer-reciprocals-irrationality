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
def q11EdgeS004G021082F01U : Rat := ((5148060975422639959789 : Rat) / 1446370555210134805000)
def q11EdgeS004G021082F01LogArgument : Rat := ((27789765342391338105734889804160447536924521 : Rat) / 2091987782978873614109490186272388025000000)
def q11EdgeS004G021082F01AtanArgument : Rat := ((5148060975422639959789 : Rat) / 1134563147525000000000)
theorem q11EdgeS004G021082F01U_exact : q11EdgeS004G021082X + frequencyEdge 1 = q11EdgeS004G021082F01U := by
  have hBridge1 : q11EdgeS004G021082X = N3.frac (2978505142607437752289) (1446370555210134805000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1446370555210134805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1446370555210134805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((2978505142607437752289 : Int) * 2 + (3 : Int) * 1446370555210134805000) * (1446370555210134805000 : Int) = (5148060975422639959789 : Int) * 1446370555210134805000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G021082X + frequencyEdge 1) = N3.frac (5148060975422639959789) (1446370555210134805000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G021082F01U = N3.frac (5148060975422639959789) (1446370555210134805000) := rfl
  have hInt9 : (1446370555210134805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1446370555210134805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5148060975422639959789 : Int) * 1446370555210134805000 = (5148060975422639959789 : Int) * 1446370555210134805000 := rfl
  have hBridge12 : (q11EdgeS004G021082X + frequencyEdge 1) = q11EdgeS004G021082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G021082F01LogArgument_exact : q11EdgeS004G021082F01U ^ 2 + q11EdgeS004G021082Y ^ 2 = q11EdgeS004G021082F01LogArgument := by
  have hBridge1 : q11EdgeS004G021082F01U = N3.frac (5148060975422639959789) (1446370555210134805000) := rfl
  have hInt2 : (1446370555210134805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1446370555210134805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2091987782978873614109490186272388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5148060975422639959789 : Int) * (5148060975422639959789 : Int) * (2091987782978873614109490186272388025000000 : Int) = (26502531806669503192109264804160447536924521 : Int) * 1446370555210134805000 * 1446370555210134805000 := rfl
  have hBridge6 : (q11EdgeS004G021082F01U * q11EdgeS004G021082F01U) = N3.frac (26502531806669503192109264804160447536924521) (2091987782978873614109490186272388025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082F01U ^ 2) = (q11EdgeS004G021082F01U * q11EdgeS004G021082F01U) := pow_two q11EdgeS004G021082F01U
  have hBridge8 : (q11EdgeS004G021082F01U ^ 2) = N3.frac (26502531806669503192109264804160447536924521) (2091987782978873614109490186272388025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((26502531806669503192109264804160447536924521 : Int) * 83679511319154944564379607450895521 + (51489341428873396545025000000000000 : Int) * 2091987782978873614109490186272388025000000) * (2091987782978873614109490186272388025000000 : Int) = (27789765342391338105734889804160447536924521 : Int) * 2091987782978873614109490186272388025000000 * 83679511319154944564379607450895521 := rfl
  have hBridge21 : ((q11EdgeS004G021082F01U ^ 2) + (q11EdgeS004G021082Y ^ 2)) = N3.frac (27789765342391338105734889804160447536924521) (2091987782978873614109490186272388025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G021082F01LogArgument = N3.frac (27789765342391338105734889804160447536924521) (2091987782978873614109490186272388025000000) := rfl
  have hInt23 : (2091987782978873614109490186272388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2091987782978873614109490186272388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (27789765342391338105734889804160447536924521 : Int) * 2091987782978873614109490186272388025000000 = (27789765342391338105734889804160447536924521 : Int) * 2091987782978873614109490186272388025000000 := rfl
  have hBridge26 : ((q11EdgeS004G021082F01U ^ 2) + (q11EdgeS004G021082Y ^ 2)) = q11EdgeS004G021082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G021082F01AtanArgument_exact : q11EdgeS004G021082F01U / q11EdgeS004G021082Y = q11EdgeS004G021082F01AtanArgument := by
  have hBridge1 : q11EdgeS004G021082F01U = N3.frac (5148060975422639959789) (1446370555210134805000) := rfl
  have hBridge2 : q11EdgeS004G021082Y = N3.frac (226912629505000000) (289274111042026961) := rfl
  have hInt3 : (1446370555210134805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (289274111042026961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1134563147525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (226912629505000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5148060975422639959789 : Int) * 289274111042026961 * (1134563147525000000000 : Int) = (5148060975422639959789 : Int) * 1446370555210134805000 * (226912629505000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G021082F01U / q11EdgeS004G021082Y) = N3.frac (5148060975422639959789) (1134563147525000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G021082F01AtanArgument = N3.frac (5148060975422639959789) (1134563147525000000000) := rfl
  have hInt10 : (1134563147525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1134563147525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5148060975422639959789 : Int) * 1134563147525000000000 = (5148060975422639959789 : Int) * 1134563147525000000000 := rfl
  have hBridge13 : (q11EdgeS004G021082F01U / q11EdgeS004G021082Y) = q11EdgeS004G021082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G021082F01LogK : Int := 4
def q11EdgeS004G021082F01LogDown : Rat := ((912862947137 : Rat) / 1099511627776)
def q11EdgeS004G021082F01LogUp : Rat := ((456431473569 : Rat) / 549755813888)
def q11EdgeS004G021082F01LogY : Rat := ((-186648680639 : Rat) / 2012374574913)
theorem q11EdgeS004G021082F01LogK_exact : logRed q11EdgeS004G021082F01LogArgument = q11EdgeS004G021082F01LogK := by
  have hBridge1 : q11EdgeS004G021082F01LogArgument = N3.frac (27789765342391338105734889804160447536924521) (2091987782978873614109490186272388025000000) := rfl
  have hInt2 : (2091987782978873614109490186272388025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (482971864342697785231095228865023655857881 : Int) * 27789765342391338105734889804160447536924521 + (-6415751987781266822810141438920966968157464 : Int) * 2091987782978873614109490186272388025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G021082F01LogArgument.num = (27789765342391338105734889804160447536924521 : Int) ∧ q11EdgeS004G021082F01LogArgument.den = (2091987782978873614109490186272388025000000 : Nat) := N3.canonical hInt2 (482971864342697785231095228865023655857881) (-6415751987781266822810141438920966968157464) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 27789765342391338105734889804160447536924521 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (27789765342391338105734889804160447536924521 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 27789765342391338105734889804160447536924521 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 2091987782978873614109490186272388025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (2091987782978873614109490186272388025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 2091987782978873614109490186272388025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (2091987782978873614109490186272388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (33471804527661977825751842980358208400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (27789765342391338105734889804160447536924521 : Int) * 1 * (33471804527661977825751842980358208400000000 : Int) = (27789765342391338105734889804160447536924521 : Int) * 2091987782978873614109490186272388025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS004G021082F01LogArgument / pow2z (4 : Int)) = N3.frac (27789765342391338105734889804160447536924521) (33471804527661977825751842980358208400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (33471804527661977825751842980358208400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33471804527661977825751842980358208399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (27789765342391338105734889804160447536924521 : Int) * 3 ≤ (4 : Int) * 33471804527661977825751842980358208400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50517922083473896985802702508951490989226437 rfl
  have hBridge42 : (q11EdgeS004G021082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (33471804527661977825751842980358208400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33471804527661977825751842980358208399999999 rfl
  have hInt45 : (2 : Int) * 33471804527661977825751842980358208400000000 ≤ (27789765342391338105734889804160447536924521 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16425686971850058665700983451764925810773563 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G021082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 140 = 4 := rfl
  have he : (Nat.log2 q11EdgeS004G021082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G021082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 27789765342391338105734889804160447536924521 : Int) - (Nat.log2 2091987782978873614109490186272388025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G021082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS004G021082F01LogDown_exact : rdn (q11EdgeS004G021082F01LogArgument / pow2z q11EdgeS004G021082F01LogK) = q11EdgeS004G021082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G021082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS004G021082F01LogK]
  have hBridge8 : pow2z q11EdgeS004G021082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082F01LogArgument = N3.frac (27789765342391338105734889804160447536924521) (2091987782978873614109490186272388025000000) := rfl
  have hInt10 : (2091987782978873614109490186272388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (33471804527661977825751842980358208400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27789765342391338105734889804160447536924521 : Int) * 1 * (33471804527661977825751842980358208400000000 : Int) = (27789765342391338105734889804160447536924521 : Int) * 2091987782978873614109490186272388025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS004G021082F01LogArgument / pow2z q11EdgeS004G021082F01LogK) = N3.frac (27789765342391338105734889804160447536924521) (33471804527661977825751842980358208400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (33471804527661977825751842980358208400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (912862947137 : Int) * 33471804527661977825751842980358208400000000 ≤ (27789765342391338105734889804160447536924521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10676818885174253429379804427300598759095296 rfl
  have hInt18 : (27789765342391338105734889804160447536924521 : Int) * 1099511627776 < ((912862947137 : Int)+1) * 33471804527661977825751842980358208400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22794985642487724396372038553057609640904703 rfl
  have hBridge19 : (rdn (q11EdgeS004G021082F01LogArgument / pow2z q11EdgeS004G021082F01LogK)) = N3.frac (912862947137) 1099511627776 := root129_rdn_cert (912862947137 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G021082F01LogDown = N3.frac (912862947137) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (912862947137 : Int) * 1099511627776 = (912862947137 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G021082F01LogArgument / pow2z q11EdgeS004G021082F01LogK)) = q11EdgeS004G021082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G021082F01LogUp_exact : rup (q11EdgeS004G021082F01LogArgument / pow2z q11EdgeS004G021082F01LogK) = q11EdgeS004G021082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G021082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS004G021082F01LogK]
  have hBridge8 : pow2z q11EdgeS004G021082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082F01LogArgument = N3.frac (27789765342391338105734889804160447536924521) (2091987782978873614109490186272388025000000) := rfl
  have hInt10 : (2091987782978873614109490186272388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (33471804527661977825751842980358208400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27789765342391338105734889804160447536924521 : Int) * 1 * (33471804527661977825751842980358208400000000 : Int) = (27789765342391338105734889804160447536924521 : Int) * 2091987782978873614109490186272388025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS004G021082F01LogArgument / pow2z q11EdgeS004G021082F01LogK) = N3.frac (27789765342391338105734889804160447536924521) (33471804527661977825751842980358208400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (33471804527661977825751842980358208400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((912862947138 : Int)-1) * 33471804527661977825751842980358208400000000 < (27789765342391338105734889804160447536924521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10676818885174253429379804427300598759095295 rfl
  have hInt18 : (27789765342391338105734889804160447536924521 : Int) * 1099511627776 ≤ (912862947138 : Int) * 33471804527661977825751842980358208400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22794985642487724396372038553057609640904704 rfl
  have hBridge19 : (rup (q11EdgeS004G021082F01LogArgument / pow2z q11EdgeS004G021082F01LogK)) = N3.frac (912862947138) 1099511627776 := root129_rup_cert (912862947138 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G021082F01LogUp = N3.frac (456431473569) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (912862947138 : Int) * 549755813888 = (456431473569 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G021082F01LogArgument / pow2z q11EdgeS004G021082F01LogK)) = q11EdgeS004G021082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G021082F01LogY_exact : logCoordinate q11EdgeS004G021082F01LogDown = q11EdgeS004G021082F01LogY := by
  have hBridge1 : q11EdgeS004G021082F01LogDown = N3.frac (912862947137) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((912862947137 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-186648680639 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G021082F01LogDown - (1 : Rat)) = N3.frac (-186648680639) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((912862947137 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2012374574913 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G021082F01LogDown + (1 : Rat)) = N3.frac (2012374574913) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2012374574913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2012374574913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-186648680639 : Int) * 1099511627776 * (2012374574913 : Int) = (-186648680639 : Int) * 1099511627776 * (2012374574913 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G021082F01LogDown - (1 : Rat)) / (q11EdgeS004G021082F01LogDown + (1 : Rat))) = N3.frac (-186648680639) (2012374574913) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G021082F01LogDown = ((q11EdgeS004G021082F01LogDown - (1 : Rat)) / (q11EdgeS004G021082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G021082F01LogDown = N3.frac (-186648680639) (2012374574913) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G021082F01LogY = N3.frac (-186648680639) (2012374574913) := rfl
  have hInt23 : (2012374574913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2012374574913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-186648680639 : Int) * 2012374574913 = (-186648680639 : Int) * 2012374574913 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G021082F01LogDown = q11EdgeS004G021082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G021082F01LogH0 : Rat := ((46725769761036552632135862912947610605420547270164058874105741493410671425422500370199098870137339638734753573739624227334572 : Rat) / 46591472527194107377027683581814803478139505313892101057384032016054120399277137776536794990186735147633284548916333966972985)
def q11EdgeS004G021082F01LogH1 : Rat := ((3854936412419727595077021147907498989889308633021926480594947197688385656017821386250750807014530547 : Rat) / 11505057493305824926069258200440784343472901640136242482718573067655229118618289964687060792876699065)
def q11EdgeS004G021082F01LogH2 : Rat := ((571714861830558784653599641038440464512715054622585010189298086225310771552 : Rat) / 2840999452142536761504825644541925186311230280359888711255502341954520515385)
def q11EdgeS004G021082F01LogH3 : Rat := ((20179106983362976531319641930240032986340754399295 : Rat) / 140308345121620420576925626030223968841956300445733)
def q11EdgeS004G021082F01LogH4 : Rat := ((553823522187377366167508 : Rat) / 4949573969702116882059251)
def q11EdgeS004G021082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G021082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G021082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G021082F01LogP1 : Rat := ((34837729984279413448321 : Rat) / 4049651429756277448957569)
def q11EdgeS004G021082F01LogP2 : Rat := ((1213667430457560900789088744188830632137719041 : Rat) / 16399676702527062145354943302233970384124762389761)
def q11EdgeS004G021082F01LogP3 : Rat := ((42281418232994719234785120757600472927066977268911659665017271180161 : Rat) / 66412974205929430788424495586694355004678110449971424418959795006729051009)
def q11EdgeS004G021082F01LogP4 : Rat := ((1472988631753458425267718594334093328588205023287582345414408313808679579119894358253959681 : Rat) / 268949395947408894375644996893420932704561337042145928167447162620511849526141843330346875677637121)
def q11EdgeS004G021082F01LogP5 : Rat := ((51315580222940165910582488756428739396859214478201097025877094910782998561672818257718073698433747327120711145601 : Rat) / 1089151305830511601021426369445021380008455968376698466276509839336330087255829194776184817952417185269349508935706508318849)
def q11EdgeS004G021082F01LogP6 : Rat := ((1787718327793418285803718853161512073374436296785896771074409190477084090367969691288944960838210467340238042261935762105794153719985921 : Rat) / 4410683142877447907979801517569008459769067917161608730276391771924549246765364369624202275061816199840214163010657141457162294595646437481723918081)
theorem q11EdgeS004G021082F01LogH6_exact : hsum (q11EdgeS004G021082F01LogY ^ 2) 6 0 = q11EdgeS004G021082F01LogH6 := by
  have hBridge1 : q11EdgeS004G021082F01LogY = N3.frac (-186648680639) (2012374574913) := rfl
  have hInt2 : (2012374574913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2012374574913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4049651429756277448957569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-186648680639 : Int) * (-186648680639 : Int) * (4049651429756277448957569 : Int) = (34837729984279413448321 : Int) * 2012374574913 * 2012374574913 := rfl
  have hBridge6 : (q11EdgeS004G021082F01LogY * q11EdgeS004G021082F01LogY) = N3.frac (34837729984279413448321) (4049651429756277448957569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082F01LogY ^ 2) = (q11EdgeS004G021082F01LogY * q11EdgeS004G021082F01LogY) := pow_two q11EdgeS004G021082F01LogY
  have hBridge8 : (q11EdgeS004G021082F01LogY ^ 2) = N3.frac (34837729984279413448321) (4049651429756277448957569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G021082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G021082F01LogH5_exact : hsum (q11EdgeS004G021082F01LogY ^ 2) 5 1 = q11EdgeS004G021082F01LogH5 := by
  have hBridge1 : q11EdgeS004G021082F01LogY = N3.frac (-186648680639) (2012374574913) := rfl
  have hInt2 : (2012374574913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2012374574913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4049651429756277448957569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-186648680639 : Int) * (-186648680639 : Int) * (4049651429756277448957569 : Int) = (34837729984279413448321 : Int) * 2012374574913 * 2012374574913 := rfl
  have hBridge6 : (q11EdgeS004G021082F01LogY * q11EdgeS004G021082F01LogY) = N3.frac (34837729984279413448321) (4049651429756277448957569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082F01LogY ^ 2) = (q11EdgeS004G021082F01LogY * q11EdgeS004G021082F01LogY) := pow_two q11EdgeS004G021082F01LogY
  have hBridge8 : (q11EdgeS004G021082F01LogY ^ 2) = N3.frac (34837729984279413448321) (4049651429756277448957569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G021082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4049651429756277448957569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34837729984279413448321 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4049651429756277448957569 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G021082F01LogY ^ 2) * q11EdgeS004G021082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G021082F01LogY ^ 2) * q11EdgeS004G021082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G021082F01LogY ^ 2) * q11EdgeS004G021082F01LogH6)) = q11EdgeS004G021082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G021082F01LogY ^ 2) 5 0 q11EdgeS004G021082F01LogH6 q11EdgeS004G021082F01LogH5 q11EdgeS004G021082F01LogH6_exact hBridge32
theorem q11EdgeS004G021082F01LogH4_exact : hsum (q11EdgeS004G021082F01LogY ^ 2) 4 2 = q11EdgeS004G021082F01LogH4 := by
  have hBridge1 : q11EdgeS004G021082F01LogY = N3.frac (-186648680639) (2012374574913) := rfl
  have hInt2 : (2012374574913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2012374574913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4049651429756277448957569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-186648680639 : Int) * (-186648680639 : Int) * (4049651429756277448957569 : Int) = (34837729984279413448321 : Int) * 2012374574913 * 2012374574913 := rfl
  have hBridge6 : (q11EdgeS004G021082F01LogY * q11EdgeS004G021082F01LogY) = N3.frac (34837729984279413448321) (4049651429756277448957569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082F01LogY ^ 2) = (q11EdgeS004G021082F01LogY * q11EdgeS004G021082F01LogY) := pow_two q11EdgeS004G021082F01LogY
  have hBridge8 : (q11EdgeS004G021082F01LogY ^ 2) = N3.frac (34837729984279413448321) (4049651429756277448957569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082F01LogH4 = N3.frac (553823522187377366167508) (4949573969702116882059251) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G021082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4049651429756277448957569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (44546165727319051938533259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34837729984279413448321 : Int) * (1 : Int) * (44546165727319051938533259 : Int) = (34837729984279413448321 : Int) * 4049651429756277448957569 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G021082F01LogY ^ 2) * q11EdgeS004G021082F01LogH5) = N3.frac (34837729984279413448321) (44546165727319051938533259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (44546165727319051938533259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4949573969702116882059251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 44546165727319051938533259 + (34837729984279413448321 : Int) * 9) * (4949573969702116882059251 : Int) = (553823522187377366167508 : Int) * 9 * 44546165727319051938533259 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G021082F01LogY ^ 2) * q11EdgeS004G021082F01LogH5)) = N3.frac (553823522187377366167508) (4949573969702116882059251) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4949573969702116882059251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4949573969702116882059251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (553823522187377366167508 : Int) * 4949573969702116882059251 = (553823522187377366167508 : Int) * 4949573969702116882059251 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G021082F01LogY ^ 2) * q11EdgeS004G021082F01LogH5)) = q11EdgeS004G021082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G021082F01LogY ^ 2) 4 1 q11EdgeS004G021082F01LogH5 q11EdgeS004G021082F01LogH4 q11EdgeS004G021082F01LogH5_exact hBridge32
theorem q11EdgeS004G021082F01LogH3_exact : hsum (q11EdgeS004G021082F01LogY ^ 2) 3 3 = q11EdgeS004G021082F01LogH3 := by
  have hBridge1 : q11EdgeS004G021082F01LogY = N3.frac (-186648680639) (2012374574913) := rfl
  have hInt2 : (2012374574913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2012374574913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4049651429756277448957569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-186648680639 : Int) * (-186648680639 : Int) * (4049651429756277448957569 : Int) = (34837729984279413448321 : Int) * 2012374574913 * 2012374574913 := rfl
  have hBridge6 : (q11EdgeS004G021082F01LogY * q11EdgeS004G021082F01LogY) = N3.frac (34837729984279413448321) (4049651429756277448957569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082F01LogY ^ 2) = (q11EdgeS004G021082F01LogY * q11EdgeS004G021082F01LogY) := pow_two q11EdgeS004G021082F01LogY
  have hBridge8 : (q11EdgeS004G021082F01LogY ^ 2) = N3.frac (34837729984279413448321) (4049651429756277448957569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082F01LogH3 = N3.frac (20179106983362976531319641930240032986340754399295) (140308345121620420576925626030223968841956300445733) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G021082F01LogH4 = N3.frac (553823522187377366167508) (4949573969702116882059251) := rfl
  have hInt19 : (4049651429756277448957569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4949573969702116882059251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (20044049303088631510989375147174852691708042920819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34837729984279413448321 : Int) * (553823522187377366167508 : Int) * (20044049303088631510989375147174852691708042920819 : Int) = (19293954324906431475752397580740042090387354068 : Int) * 4049651429756277448957569 * 4949573969702116882059251 := rfl
  have hBridge23 : ((q11EdgeS004G021082F01LogY ^ 2) * q11EdgeS004G021082F01LogH4) = N3.frac (19293954324906431475752397580740042090387354068) (20044049303088631510989375147174852691708042920819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (20044049303088631510989375147174852691708042920819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (140308345121620420576925626030223968841956300445733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 20044049303088631510989375147174852691708042920819 + (19293954324906431475752397580740042090387354068 : Int) * 7) * (140308345121620420576925626030223968841956300445733 : Int) = (20179106983362976531319641930240032986340754399295 : Int) * 7 * 20044049303088631510989375147174852691708042920819 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G021082F01LogY ^ 2) * q11EdgeS004G021082F01LogH4)) = N3.frac (20179106983362976531319641930240032986340754399295) (140308345121620420576925626030223968841956300445733) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (140308345121620420576925626030223968841956300445733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (140308345121620420576925626030223968841956300445733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (20179106983362976531319641930240032986340754399295 : Int) * 140308345121620420576925626030223968841956300445733 = (20179106983362976531319641930240032986340754399295 : Int) * 140308345121620420576925626030223968841956300445733 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G021082F01LogY ^ 2) * q11EdgeS004G021082F01LogH4)) = q11EdgeS004G021082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G021082F01LogY ^ 2) 3 2 q11EdgeS004G021082F01LogH4 q11EdgeS004G021082F01LogH3 q11EdgeS004G021082F01LogH4_exact hBridge32
theorem q11EdgeS004G021082F01LogH2_exact : hsum (q11EdgeS004G021082F01LogY ^ 2) 2 4 = q11EdgeS004G021082F01LogH2 := by
  have hBridge1 : q11EdgeS004G021082F01LogY = N3.frac (-186648680639) (2012374574913) := rfl
  have hInt2 : (2012374574913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2012374574913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4049651429756277448957569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-186648680639 : Int) * (-186648680639 : Int) * (4049651429756277448957569 : Int) = (34837729984279413448321 : Int) * 2012374574913 * 2012374574913 := rfl
  have hBridge6 : (q11EdgeS004G021082F01LogY * q11EdgeS004G021082F01LogY) = N3.frac (34837729984279413448321) (4049651429756277448957569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082F01LogY ^ 2) = (q11EdgeS004G021082F01LogY * q11EdgeS004G021082F01LogY) := pow_two q11EdgeS004G021082F01LogY
  have hBridge8 : (q11EdgeS004G021082F01LogY ^ 2) = N3.frac (34837729984279413448321) (4049651429756277448957569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082F01LogH2 = N3.frac (571714861830558784653599641038440464512715054622585010189298086225310771552) (2840999452142536761504825644541925186311230280359888711255502341954520515385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G021082F01LogH3 = N3.frac (20179106983362976531319641930240032986340754399295) (140308345121620420576925626030223968841956300445733) := rfl
  have hInt19 : (4049651429756277448957569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (140308345121620420576925626030223968841956300445733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (568199890428507352300965128908385037262246056071977742251100468390904103077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34837729984279413448321 : Int) * (20179106983362976531319641930240032986340754399295 : Int) * (568199890428507352300965128908385037262246056071977742251100468390904103077 : Int) = (702994280410286470526902426011085450093799710121453587639523566881333695 : Int) * 4049651429756277448957569 * 140308345121620420576925626030223968841956300445733 := rfl
  have hBridge23 : ((q11EdgeS004G021082F01LogY ^ 2) * q11EdgeS004G021082F01LogH3) = N3.frac (702994280410286470526902426011085450093799710121453587639523566881333695) (568199890428507352300965128908385037262246056071977742251100468390904103077) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (568199890428507352300965128908385037262246056071977742251100468390904103077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2840999452142536761504825644541925186311230280359888711255502341954520515385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 568199890428507352300965128908385037262246056071977742251100468390904103077 + (702994280410286470526902426011085450093799710121453587639523566881333695 : Int) * 5) * (2840999452142536761504825644541925186311230280359888711255502341954520515385 : Int) = (571714861830558784653599641038440464512715054622585010189298086225310771552 : Int) * 5 * 568199890428507352300965128908385037262246056071977742251100468390904103077 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G021082F01LogY ^ 2) * q11EdgeS004G021082F01LogH3)) = N3.frac (571714861830558784653599641038440464512715054622585010189298086225310771552) (2840999452142536761504825644541925186311230280359888711255502341954520515385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2840999452142536761504825644541925186311230280359888711255502341954520515385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2840999452142536761504825644541925186311230280359888711255502341954520515385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (571714861830558784653599641038440464512715054622585010189298086225310771552 : Int) * 2840999452142536761504825644541925186311230280359888711255502341954520515385 = (571714861830558784653599641038440464512715054622585010189298086225310771552 : Int) * 2840999452142536761504825644541925186311230280359888711255502341954520515385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G021082F01LogY ^ 2) * q11EdgeS004G021082F01LogH3)) = q11EdgeS004G021082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G021082F01LogY ^ 2) 2 3 q11EdgeS004G021082F01LogH3 q11EdgeS004G021082F01LogH2 q11EdgeS004G021082F01LogH3_exact hBridge32
theorem q11EdgeS004G021082F01LogH1_exact : hsum (q11EdgeS004G021082F01LogY ^ 2) 1 5 = q11EdgeS004G021082F01LogH1 := by
  have hBridge1 : q11EdgeS004G021082F01LogY = N3.frac (-186648680639) (2012374574913) := rfl
  have hInt2 : (2012374574913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2012374574913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4049651429756277448957569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-186648680639 : Int) * (-186648680639 : Int) * (4049651429756277448957569 : Int) = (34837729984279413448321 : Int) * 2012374574913 * 2012374574913 := rfl
  have hBridge6 : (q11EdgeS004G021082F01LogY * q11EdgeS004G021082F01LogY) = N3.frac (34837729984279413448321) (4049651429756277448957569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082F01LogY ^ 2) = (q11EdgeS004G021082F01LogY * q11EdgeS004G021082F01LogY) := pow_two q11EdgeS004G021082F01LogY
  have hBridge8 : (q11EdgeS004G021082F01LogY ^ 2) = N3.frac (34837729984279413448321) (4049651429756277448957569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082F01LogH1 = N3.frac (3854936412419727595077021147907498989889308633021926480594947197688385656017821386250750807014530547) (11505057493305824926069258200440784343472901640136242482718573067655229118618289964687060792876699065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G021082F01LogH2 = N3.frac (571714861830558784653599641038440464512715054622585010189298086225310771552) (2840999452142536761504825644541925186311230280359888711255502341954520515385) := rfl
  have hInt19 : (4049651429756277448957569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2840999452142536761504825644541925186311230280359888711255502341954520515385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11505057493305824926069258200440784343472901640136242482718573067655229118618289964687060792876699065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34837729984279413448321 : Int) * (571714861830558784653599641038440464512715054622585010189298086225310771552 : Int) * (11505057493305824926069258200440784343472901640136242482718573067655229118618289964687060792876699065 : Int) = (19917247984452619720601747760570875398341419643178986355422841803309283145058064688397209388964192 : Int) * 4049651429756277448957569 * 2840999452142536761504825644541925186311230280359888711255502341954520515385 := rfl
  have hBridge23 : ((q11EdgeS004G021082F01LogY ^ 2) * q11EdgeS004G021082F01LogH2) = N3.frac (19917247984452619720601747760570875398341419643178986355422841803309283145058064688397209388964192) (11505057493305824926069258200440784343472901640136242482718573067655229118618289964687060792876699065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11505057493305824926069258200440784343472901640136242482718573067655229118618289964687060792876699065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11505057493305824926069258200440784343472901640136242482718573067655229118618289964687060792876699065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11505057493305824926069258200440784343472901640136242482718573067655229118618289964687060792876699065 + (19917247984452619720601747760570875398341419643178986355422841803309283145058064688397209388964192 : Int) * 3) * (11505057493305824926069258200440784343472901640136242482718573067655229118618289964687060792876699065 : Int) = (3854936412419727595077021147907498989889308633021926480594947197688385656017821386250750807014530547 : Int) * 3 * 11505057493305824926069258200440784343472901640136242482718573067655229118618289964687060792876699065 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G021082F01LogY ^ 2) * q11EdgeS004G021082F01LogH2)) = N3.frac (3854936412419727595077021147907498989889308633021926480594947197688385656017821386250750807014530547) (11505057493305824926069258200440784343472901640136242482718573067655229118618289964687060792876699065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11505057493305824926069258200440784343472901640136242482718573067655229118618289964687060792876699065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11505057493305824926069258200440784343472901640136242482718573067655229118618289964687060792876699065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3854936412419727595077021147907498989889308633021926480594947197688385656017821386250750807014530547 : Int) * 11505057493305824926069258200440784343472901640136242482718573067655229118618289964687060792876699065 = (3854936412419727595077021147907498989889308633021926480594947197688385656017821386250750807014530547 : Int) * 11505057493305824926069258200440784343472901640136242482718573067655229118618289964687060792876699065 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G021082F01LogY ^ 2) * q11EdgeS004G021082F01LogH2)) = q11EdgeS004G021082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G021082F01LogY ^ 2) 1 4 q11EdgeS004G021082F01LogH2 q11EdgeS004G021082F01LogH1 q11EdgeS004G021082F01LogH2_exact hBridge32
theorem q11EdgeS004G021082F01LogH0_exact : hsum (q11EdgeS004G021082F01LogY ^ 2) 0 6 = q11EdgeS004G021082F01LogH0 := by
  have hBridge1 : q11EdgeS004G021082F01LogY = N3.frac (-186648680639) (2012374574913) := rfl
  have hInt2 : (2012374574913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2012374574913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4049651429756277448957569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-186648680639 : Int) * (-186648680639 : Int) * (4049651429756277448957569 : Int) = (34837729984279413448321 : Int) * 2012374574913 * 2012374574913 := rfl
  have hBridge6 : (q11EdgeS004G021082F01LogY * q11EdgeS004G021082F01LogY) = N3.frac (34837729984279413448321) (4049651429756277448957569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082F01LogY ^ 2) = (q11EdgeS004G021082F01LogY * q11EdgeS004G021082F01LogY) := pow_two q11EdgeS004G021082F01LogY
  have hBridge8 : (q11EdgeS004G021082F01LogY ^ 2) = N3.frac (34837729984279413448321) (4049651429756277448957569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082F01LogH0 = N3.frac (46725769761036552632135862912947610605420547270164058874105741493410671425422500370199098870137339638734753573739624227334572) (46591472527194107377027683581814803478139505313892101057384032016054120399277137776536794990186735147633284548916333966972985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G021082F01LogH1 = N3.frac (3854936412419727595077021147907498989889308633021926480594947197688385656017821386250750807014530547) (11505057493305824926069258200440784343472901640136242482718573067655229118618289964687060792876699065) := rfl
  have hInt19 : (4049651429756277448957569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11505057493305824926069258200440784343472901640136242482718573067655229118618289964687060792876699065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (46591472527194107377027683581814803478139505313892101057384032016054120399277137776536794990186735147633284548916333966972985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34837729984279413448321 : Int) * (3854936412419727595077021147907498989889308633021926480594947197688385656017821386250750807014530547 : Int) * (46591472527194107377027683581814803478139505313892101057384032016054120399277137776536794990186735147633284548916333966972985 : Int) = (134297233842445255108179331132807127281041956271957816721709477356551026145362593662303879950604491101469024823290260361587 : Int) * 4049651429756277448957569 * 11505057493305824926069258200440784343472901640136242482718573067655229118618289964687060792876699065 := rfl
  have hBridge23 : ((q11EdgeS004G021082F01LogY ^ 2) * q11EdgeS004G021082F01LogH1) = N3.frac (134297233842445255108179331132807127281041956271957816721709477356551026145362593662303879950604491101469024823290260361587) (46591472527194107377027683581814803478139505313892101057384032016054120399277137776536794990186735147633284548916333966972985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (46591472527194107377027683581814803478139505313892101057384032016054120399277137776536794990186735147633284548916333966972985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (46591472527194107377027683581814803478139505313892101057384032016054120399277137776536794990186735147633284548916333966972985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 46591472527194107377027683581814803478139505313892101057384032016054120399277137776536794990186735147633284548916333966972985 + (134297233842445255108179331132807127281041956271957816721709477356551026145362593662303879950604491101469024823290260361587 : Int) * 1) * (46591472527194107377027683581814803478139505313892101057384032016054120399277137776536794990186735147633284548916333966972985 : Int) = (46725769761036552632135862912947610605420547270164058874105741493410671425422500370199098870137339638734753573739624227334572 : Int) * 1 * 46591472527194107377027683581814803478139505313892101057384032016054120399277137776536794990186735147633284548916333966972985 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G021082F01LogY ^ 2) * q11EdgeS004G021082F01LogH1)) = N3.frac (46725769761036552632135862912947610605420547270164058874105741493410671425422500370199098870137339638734753573739624227334572) (46591472527194107377027683581814803478139505313892101057384032016054120399277137776536794990186735147633284548916333966972985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (46591472527194107377027683581814803478139505313892101057384032016054120399277137776536794990186735147633284548916333966972985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (46591472527194107377027683581814803478139505313892101057384032016054120399277137776536794990186735147633284548916333966972985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (46725769761036552632135862912947610605420547270164058874105741493410671425422500370199098870137339638734753573739624227334572 : Int) * 46591472527194107377027683581814803478139505313892101057384032016054120399277137776536794990186735147633284548916333966972985 = (46725769761036552632135862912947610605420547270164058874105741493410671425422500370199098870137339638734753573739624227334572 : Int) * 46591472527194107377027683581814803478139505313892101057384032016054120399277137776536794990186735147633284548916333966972985 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G021082F01LogY ^ 2) * q11EdgeS004G021082F01LogH1)) = q11EdgeS004G021082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G021082F01LogY ^ 2) 0 5 q11EdgeS004G021082F01LogH1 q11EdgeS004G021082F01LogH0 q11EdgeS004G021082F01LogH1_exact hBridge32
theorem q11EdgeS004G021082F01LogP0_exact : (q11EdgeS004G021082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G021082F01LogP0 := by
  have hBridge1 : q11EdgeS004G021082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G021082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G021082F01LogP1_exact : (q11EdgeS004G021082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G021082F01LogP1 := by
  have hBridge1 : q11EdgeS004G021082F01LogP1 = N3.frac (34837729984279413448321) (4049651429756277448957569) := rfl
  have hBridge2 : q11EdgeS004G021082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G021082F01LogY = N3.frac (-186648680639) (2012374574913) := rfl
  have hInt4 : (2012374574913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2012374574913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4049651429756277448957569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-186648680639 : Int) * (-186648680639 : Int) * (4049651429756277448957569 : Int) = (34837729984279413448321 : Int) * 2012374574913 * 2012374574913 := rfl
  have hBridge8 : (q11EdgeS004G021082F01LogY * q11EdgeS004G021082F01LogY) = N3.frac (34837729984279413448321) (4049651429756277448957569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082F01LogY ^ 2) = (q11EdgeS004G021082F01LogY * q11EdgeS004G021082F01LogY) := pow_two q11EdgeS004G021082F01LogY
  have hBridge10 : (q11EdgeS004G021082F01LogY ^ 2) = N3.frac (34837729984279413448321) (4049651429756277448957569) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4049651429756277448957569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4049651429756277448957569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (34837729984279413448321 : Int) * (4049651429756277448957569 : Int) = (34837729984279413448321 : Int) * 1 * 4049651429756277448957569 := rfl
  have hBridge15 : (q11EdgeS004G021082F01LogP0 * (q11EdgeS004G021082F01LogY ^ 2)) = N3.frac (34837729984279413448321) (4049651429756277448957569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4049651429756277448957569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4049651429756277448957569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34837729984279413448321 : Int) * 4049651429756277448957569 = (34837729984279413448321 : Int) * 4049651429756277448957569 := rfl
  have hBridge19 : (q11EdgeS004G021082F01LogP0 * (q11EdgeS004G021082F01LogY ^ 2)) = q11EdgeS004G021082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082F01LogY ^ 2) 0 q11EdgeS004G021082F01LogP0 q11EdgeS004G021082F01LogP1 q11EdgeS004G021082F01LogP0_exact hBridge19
theorem q11EdgeS004G021082F01LogP2_exact : (q11EdgeS004G021082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G021082F01LogP2 := by
  have hBridge1 : q11EdgeS004G021082F01LogP2 = N3.frac (1213667430457560900789088744188830632137719041) (16399676702527062145354943302233970384124762389761) := rfl
  have hBridge2 : q11EdgeS004G021082F01LogP1 = N3.frac (34837729984279413448321) (4049651429756277448957569) := rfl
  have hBridge3 : q11EdgeS004G021082F01LogY = N3.frac (-186648680639) (2012374574913) := rfl
  have hInt4 : (2012374574913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2012374574913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4049651429756277448957569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-186648680639 : Int) * (-186648680639 : Int) * (4049651429756277448957569 : Int) = (34837729984279413448321 : Int) * 2012374574913 * 2012374574913 := rfl
  have hBridge8 : (q11EdgeS004G021082F01LogY * q11EdgeS004G021082F01LogY) = N3.frac (34837729984279413448321) (4049651429756277448957569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082F01LogY ^ 2) = (q11EdgeS004G021082F01LogY * q11EdgeS004G021082F01LogY) := pow_two q11EdgeS004G021082F01LogY
  have hBridge10 : (q11EdgeS004G021082F01LogY ^ 2) = N3.frac (34837729984279413448321) (4049651429756277448957569) := hBridge9.trans hBridge8
  have hInt11 : (4049651429756277448957569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4049651429756277448957569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16399676702527062145354943302233970384124762389761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34837729984279413448321 : Int) * (34837729984279413448321 : Int) * (16399676702527062145354943302233970384124762389761 : Int) = (1213667430457560900789088744188830632137719041 : Int) * 4049651429756277448957569 * 4049651429756277448957569 := rfl
  have hBridge15 : (q11EdgeS004G021082F01LogP1 * (q11EdgeS004G021082F01LogY ^ 2)) = N3.frac (1213667430457560900789088744188830632137719041) (16399676702527062145354943302233970384124762389761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (16399676702527062145354943302233970384124762389761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (16399676702527062145354943302233970384124762389761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1213667430457560900789088744188830632137719041 : Int) * 16399676702527062145354943302233970384124762389761 = (1213667430457560900789088744188830632137719041 : Int) * 16399676702527062145354943302233970384124762389761 := rfl
  have hBridge19 : (q11EdgeS004G021082F01LogP1 * (q11EdgeS004G021082F01LogY ^ 2)) = q11EdgeS004G021082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082F01LogY ^ 2) 1 q11EdgeS004G021082F01LogP1 q11EdgeS004G021082F01LogP2 q11EdgeS004G021082F01LogP1_exact hBridge19
theorem q11EdgeS004G021082F01LogP3_exact : (q11EdgeS004G021082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G021082F01LogP3 := by
  have hBridge1 : q11EdgeS004G021082F01LogP3 = N3.frac (42281418232994719234785120757600472927066977268911659665017271180161) (66412974205929430788424495586694355004678110449971424418959795006729051009) := rfl
  have hBridge2 : q11EdgeS004G021082F01LogP2 = N3.frac (1213667430457560900789088744188830632137719041) (16399676702527062145354943302233970384124762389761) := rfl
  have hBridge3 : q11EdgeS004G021082F01LogY = N3.frac (-186648680639) (2012374574913) := rfl
  have hInt4 : (2012374574913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2012374574913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4049651429756277448957569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-186648680639 : Int) * (-186648680639 : Int) * (4049651429756277448957569 : Int) = (34837729984279413448321 : Int) * 2012374574913 * 2012374574913 := rfl
  have hBridge8 : (q11EdgeS004G021082F01LogY * q11EdgeS004G021082F01LogY) = N3.frac (34837729984279413448321) (4049651429756277448957569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082F01LogY ^ 2) = (q11EdgeS004G021082F01LogY * q11EdgeS004G021082F01LogY) := pow_two q11EdgeS004G021082F01LogY
  have hBridge10 : (q11EdgeS004G021082F01LogY ^ 2) = N3.frac (34837729984279413448321) (4049651429756277448957569) := hBridge9.trans hBridge8
  have hInt11 : (16399676702527062145354943302233970384124762389761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4049651429756277448957569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (66412974205929430788424495586694355004678110449971424418959795006729051009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1213667430457560900789088744188830632137719041 : Int) * (34837729984279413448321 : Int) * (66412974205929430788424495586694355004678110449971424418959795006729051009 : Int) = (42281418232994719234785120757600472927066977268911659665017271180161 : Int) * 16399676702527062145354943302233970384124762389761 * 4049651429756277448957569 := rfl
  have hBridge15 : (q11EdgeS004G021082F01LogP2 * (q11EdgeS004G021082F01LogY ^ 2)) = N3.frac (42281418232994719234785120757600472927066977268911659665017271180161) (66412974205929430788424495586694355004678110449971424418959795006729051009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (66412974205929430788424495586694355004678110449971424418959795006729051009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (66412974205929430788424495586694355004678110449971424418959795006729051009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (42281418232994719234785120757600472927066977268911659665017271180161 : Int) * 66412974205929430788424495586694355004678110449971424418959795006729051009 = (42281418232994719234785120757600472927066977268911659665017271180161 : Int) * 66412974205929430788424495586694355004678110449971424418959795006729051009 := rfl
  have hBridge19 : (q11EdgeS004G021082F01LogP2 * (q11EdgeS004G021082F01LogY ^ 2)) = q11EdgeS004G021082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082F01LogY ^ 2) 2 q11EdgeS004G021082F01LogP2 q11EdgeS004G021082F01LogP3 q11EdgeS004G021082F01LogP2_exact hBridge19
theorem q11EdgeS004G021082F01LogP4_exact : (q11EdgeS004G021082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G021082F01LogP4 := by
  have hBridge1 : q11EdgeS004G021082F01LogP4 = N3.frac (1472988631753458425267718594334093328588205023287582345414408313808679579119894358253959681) (268949395947408894375644996893420932704561337042145928167447162620511849526141843330346875677637121) := rfl
  have hBridge2 : q11EdgeS004G021082F01LogP3 = N3.frac (42281418232994719234785120757600472927066977268911659665017271180161) (66412974205929430788424495586694355004678110449971424418959795006729051009) := rfl
  have hBridge3 : q11EdgeS004G021082F01LogY = N3.frac (-186648680639) (2012374574913) := rfl
  have hInt4 : (2012374574913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2012374574913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4049651429756277448957569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-186648680639 : Int) * (-186648680639 : Int) * (4049651429756277448957569 : Int) = (34837729984279413448321 : Int) * 2012374574913 * 2012374574913 := rfl
  have hBridge8 : (q11EdgeS004G021082F01LogY * q11EdgeS004G021082F01LogY) = N3.frac (34837729984279413448321) (4049651429756277448957569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082F01LogY ^ 2) = (q11EdgeS004G021082F01LogY * q11EdgeS004G021082F01LogY) := pow_two q11EdgeS004G021082F01LogY
  have hBridge10 : (q11EdgeS004G021082F01LogY ^ 2) = N3.frac (34837729984279413448321) (4049651429756277448957569) := hBridge9.trans hBridge8
  have hInt11 : (66412974205929430788424495586694355004678110449971424418959795006729051009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4049651429756277448957569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (268949395947408894375644996893420932704561337042145928167447162620511849526141843330346875677637121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (42281418232994719234785120757600472927066977268911659665017271180161 : Int) * (34837729984279413448321 : Int) * (268949395947408894375644996893420932704561337042145928167447162620511849526141843330346875677637121 : Int) = (1472988631753458425267718594334093328588205023287582345414408313808679579119894358253959681 : Int) * 66412974205929430788424495586694355004678110449971424418959795006729051009 * 4049651429756277448957569 := rfl
  have hBridge15 : (q11EdgeS004G021082F01LogP3 * (q11EdgeS004G021082F01LogY ^ 2)) = N3.frac (1472988631753458425267718594334093328588205023287582345414408313808679579119894358253959681) (268949395947408894375644996893420932704561337042145928167447162620511849526141843330346875677637121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (268949395947408894375644996893420932704561337042145928167447162620511849526141843330346875677637121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (268949395947408894375644996893420932704561337042145928167447162620511849526141843330346875677637121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1472988631753458425267718594334093328588205023287582345414408313808679579119894358253959681 : Int) * 268949395947408894375644996893420932704561337042145928167447162620511849526141843330346875677637121 = (1472988631753458425267718594334093328588205023287582345414408313808679579119894358253959681 : Int) * 268949395947408894375644996893420932704561337042145928167447162620511849526141843330346875677637121 := rfl
  have hBridge19 : (q11EdgeS004G021082F01LogP3 * (q11EdgeS004G021082F01LogY ^ 2)) = q11EdgeS004G021082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082F01LogY ^ 2) 3 q11EdgeS004G021082F01LogP3 q11EdgeS004G021082F01LogP4 q11EdgeS004G021082F01LogP3_exact hBridge19
theorem q11EdgeS004G021082F01LogP5_exact : (q11EdgeS004G021082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G021082F01LogP5 := by
  have hBridge1 : q11EdgeS004G021082F01LogP5 = N3.frac (51315580222940165910582488756428739396859214478201097025877094910782998561672818257718073698433747327120711145601) (1089151305830511601021426369445021380008455968376698466276509839336330087255829194776184817952417185269349508935706508318849) := rfl
  have hBridge2 : q11EdgeS004G021082F01LogP4 = N3.frac (1472988631753458425267718594334093328588205023287582345414408313808679579119894358253959681) (268949395947408894375644996893420932704561337042145928167447162620511849526141843330346875677637121) := rfl
  have hBridge3 : q11EdgeS004G021082F01LogY = N3.frac (-186648680639) (2012374574913) := rfl
  have hInt4 : (2012374574913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2012374574913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4049651429756277448957569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-186648680639 : Int) * (-186648680639 : Int) * (4049651429756277448957569 : Int) = (34837729984279413448321 : Int) * 2012374574913 * 2012374574913 := rfl
  have hBridge8 : (q11EdgeS004G021082F01LogY * q11EdgeS004G021082F01LogY) = N3.frac (34837729984279413448321) (4049651429756277448957569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082F01LogY ^ 2) = (q11EdgeS004G021082F01LogY * q11EdgeS004G021082F01LogY) := pow_two q11EdgeS004G021082F01LogY
  have hBridge10 : (q11EdgeS004G021082F01LogY ^ 2) = N3.frac (34837729984279413448321) (4049651429756277448957569) := hBridge9.trans hBridge8
  have hInt11 : (268949395947408894375644996893420932704561337042145928167447162620511849526141843330346875677637121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4049651429756277448957569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1089151305830511601021426369445021380008455968376698466276509839336330087255829194776184817952417185269349508935706508318849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1472988631753458425267718594334093328588205023287582345414408313808679579119894358253959681 : Int) * (34837729984279413448321 : Int) * (1089151305830511601021426369445021380008455968376698466276509839336330087255829194776184817952417185269349508935706508318849 : Int) = (51315580222940165910582488756428739396859214478201097025877094910782998561672818257718073698433747327120711145601 : Int) * 268949395947408894375644996893420932704561337042145928167447162620511849526141843330346875677637121 * 4049651429756277448957569 := rfl
  have hBridge15 : (q11EdgeS004G021082F01LogP4 * (q11EdgeS004G021082F01LogY ^ 2)) = N3.frac (51315580222940165910582488756428739396859214478201097025877094910782998561672818257718073698433747327120711145601) (1089151305830511601021426369445021380008455968376698466276509839336330087255829194776184817952417185269349508935706508318849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1089151305830511601021426369445021380008455968376698466276509839336330087255829194776184817952417185269349508935706508318849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1089151305830511601021426369445021380008455968376698466276509839336330087255829194776184817952417185269349508935706508318849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (51315580222940165910582488756428739396859214478201097025877094910782998561672818257718073698433747327120711145601 : Int) * 1089151305830511601021426369445021380008455968376698466276509839336330087255829194776184817952417185269349508935706508318849 = (51315580222940165910582488756428739396859214478201097025877094910782998561672818257718073698433747327120711145601 : Int) * 1089151305830511601021426369445021380008455968376698466276509839336330087255829194776184817952417185269349508935706508318849 := rfl
  have hBridge19 : (q11EdgeS004G021082F01LogP4 * (q11EdgeS004G021082F01LogY ^ 2)) = q11EdgeS004G021082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082F01LogY ^ 2) 4 q11EdgeS004G021082F01LogP4 q11EdgeS004G021082F01LogP5 q11EdgeS004G021082F01LogP4_exact hBridge19
theorem q11EdgeS004G021082F01LogP6_exact : (q11EdgeS004G021082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G021082F01LogP6 := by
  have hBridge1 : q11EdgeS004G021082F01LogP6 = N3.frac (1787718327793418285803718853161512073374436296785896771074409190477084090367969691288944960838210467340238042261935762105794153719985921) (4410683142877447907979801517569008459769067917161608730276391771924549246765364369624202275061816199840214163010657141457162294595646437481723918081) := rfl
  have hBridge2 : q11EdgeS004G021082F01LogP5 = N3.frac (51315580222940165910582488756428739396859214478201097025877094910782998561672818257718073698433747327120711145601) (1089151305830511601021426369445021380008455968376698466276509839336330087255829194776184817952417185269349508935706508318849) := rfl
  have hBridge3 : q11EdgeS004G021082F01LogY = N3.frac (-186648680639) (2012374574913) := rfl
  have hInt4 : (2012374574913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2012374574913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4049651429756277448957569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-186648680639 : Int) * (-186648680639 : Int) * (4049651429756277448957569 : Int) = (34837729984279413448321 : Int) * 2012374574913 * 2012374574913 := rfl
  have hBridge8 : (q11EdgeS004G021082F01LogY * q11EdgeS004G021082F01LogY) = N3.frac (34837729984279413448321) (4049651429756277448957569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082F01LogY ^ 2) = (q11EdgeS004G021082F01LogY * q11EdgeS004G021082F01LogY) := pow_two q11EdgeS004G021082F01LogY
  have hBridge10 : (q11EdgeS004G021082F01LogY ^ 2) = N3.frac (34837729984279413448321) (4049651429756277448957569) := hBridge9.trans hBridge8
  have hInt11 : (1089151305830511601021426369445021380008455968376698466276509839336330087255829194776184817952417185269349508935706508318849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4049651429756277448957569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4410683142877447907979801517569008459769067917161608730276391771924549246765364369624202275061816199840214163010657141457162294595646437481723918081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (51315580222940165910582488756428739396859214478201097025877094910782998561672818257718073698433747327120711145601 : Int) * (34837729984279413448321 : Int) * (4410683142877447907979801517569008459769067917161608730276391771924549246765364369624202275061816199840214163010657141457162294595646437481723918081 : Int) = (1787718327793418285803718853161512073374436296785896771074409190477084090367969691288944960838210467340238042261935762105794153719985921 : Int) * 1089151305830511601021426369445021380008455968376698466276509839336330087255829194776184817952417185269349508935706508318849 * 4049651429756277448957569 := rfl
  have hBridge15 : (q11EdgeS004G021082F01LogP5 * (q11EdgeS004G021082F01LogY ^ 2)) = N3.frac (1787718327793418285803718853161512073374436296785896771074409190477084090367969691288944960838210467340238042261935762105794153719985921) (4410683142877447907979801517569008459769067917161608730276391771924549246765364369624202275061816199840214163010657141457162294595646437481723918081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4410683142877447907979801517569008459769067917161608730276391771924549246765364369624202275061816199840214163010657141457162294595646437481723918081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4410683142877447907979801517569008459769067917161608730276391771924549246765364369624202275061816199840214163010657141457162294595646437481723918081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1787718327793418285803718853161512073374436296785896771074409190477084090367969691288944960838210467340238042261935762105794153719985921 : Int) * 4410683142877447907979801517569008459769067917161608730276391771924549246765364369624202275061816199840214163010657141457162294595646437481723918081 = (1787718327793418285803718853161512073374436296785896771074409190477084090367969691288944960838210467340238042261935762105794153719985921 : Int) * 4410683142877447907979801517569008459769067917161608730276391771924549246765364369624202275061816199840214163010657141457162294595646437481723918081 := rfl
  have hBridge19 : (q11EdgeS004G021082F01LogP5 * (q11EdgeS004G021082F01LogY ^ 2)) = q11EdgeS004G021082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082F01LogY ^ 2) 5 q11EdgeS004G021082F01LogP5 q11EdgeS004G021082F01LogP6 q11EdgeS004G021082F01LogP5_exact hBridge19
def q11EdgeS004G021082F01LogPositive : QI := ⟨((710986300527 : Rat) / 274877906944), ((2843945202111 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G021082F01LogPositive_exact : logPos q11EdgeS004G021082F01LogArgument q11EdgeS004G021082F01LogK = q11EdgeS004G021082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G021082F01LogArgument q11EdgeS004G021082F01LogK q11EdgeS004G021082F01LogDown q11EdgeS004G021082F01LogUp q11EdgeS004G021082F01LogY q11EdgeS004G021082F01LogH0 q11EdgeS004G021082F01LogP6 q11EdgeS004G021082F01LogPositive
    q11EdgeS004G021082F01LogDown_exact q11EdgeS004G021082F01LogUp_exact q11EdgeS004G021082F01LogY_exact q11EdgeS004G021082F01LogH0_exact q11EdgeS004G021082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G021082F01LogDown = N3.frac (912862947137) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G021082F01LogUp = N3.frac (456431473569) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G021082F01LogY = N3.frac (-186648680639) (2012374574913) := rfl
  have hBridge7 : q11EdgeS004G021082F01LogH0 = N3.frac (46725769761036552632135862912947610605420547270164058874105741493410671425422500370199098870137339638734753573739624227334572) (46591472527194107377027683581814803478139505313892101057384032016054120399277137776536794990186735147633284548916333966972985) := rfl
  have hBridge8 : q11EdgeS004G021082F01LogP6 = N3.frac (1787718327793418285803718853161512073374436296785896771074409190477084090367969691288944960838210467340238042261935762105794153719985921) (4410683142877447907979801517569008459769067917161608730276391771924549246765364369624202275061816199840214163010657141457162294595646437481723918081) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (912862947137 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 912862947136 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G021082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2012374574913 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2012374574912 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-186648680639 : Int) * 1 < (0 : Int) * 2012374574913 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 186648680638 rfl
  have hBridge16 : q11EdgeS004G021082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G021082F01LogY) = N3.frac (186648680639) (2012374574913) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-186648680639) (2012374574913))
  have hInt18 : (2012374574913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (46591472527194107377027683581814803478139505313892101057384032016054120399277137776536794990186735147633284548916333966972985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (93759494721482959665484562169387634406411620894155721498901629248100892930097451965537566803680459149209847292135478521589603670729725305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-186648680639 : Int) * (46725769761036552632135862912947610605420547270164058874105741493410671425422500370199098870137339638734753573739624227334572 : Int) * (93759494721482959665484562169387634406411620894155721498901629248100892930097451965537566803680459149209847292135478521589603670729725305 : Int) = (-8721303277739154857841041525297442830029269169717454677928956450719899333758247177242150877857850040299278653815291059347637663431751508 : Int) * 2012374574913 * 46591472527194107377027683581814803478139505313892101057384032016054120399277137776536794990186735147633284548916333966972985 := rfl
  have hBridge22 : (q11EdgeS004G021082F01LogY * q11EdgeS004G021082F01LogH0) = N3.frac (-8721303277739154857841041525297442830029269169717454677928956450719899333758247177242150877857850040299278653815291059347637663431751508) (93759494721482959665484562169387634406411620894155721498901629248100892930097451965537566803680459149209847292135478521589603670729725305) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (93759494721482959665484562169387634406411620894155721498901629248100892930097451965537566803680459149209847292135478521589603670729725305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (93759494721482959665484562169387634406411620894155721498901629248100892930097451965537566803680459149209847292135478521589603670729725305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-8721303277739154857841041525297442830029269169717454677928956450719899333758247177242150877857850040299278653815291059347637663431751508 : Int) * (93759494721482959665484562169387634406411620894155721498901629248100892930097451965537566803680459149209847292135478521589603670729725305 : Int) = (-17442606555478309715682083050594885660058538339434909355857912901439798667516494354484301755715700080598557307630582118695275326863503016 : Int) * 1 * 93759494721482959665484562169387634406411620894155721498901629248100892930097451965537566803680459149209847292135478521589603670729725305 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G021082F01LogY * q11EdgeS004G021082F01LogH0)) = N3.frac (-17442606555478309715682083050594885660058538339434909355857912901439798667516494354484301755715700080598557307630582118695275326863503016) (93759494721482959665484562169387634406411620894155721498901629248100892930097451965537566803680459149209847292135478521589603670729725305) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2012374574913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4410683142877447907979801517569008459769067917161608730276391771924549246765364369624202275061816199840214163010657141457162294595646437481723918081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8875946614723939077475154219508045700370678911944318666113183565026115638368584463574060262834249875951188034811453253328644681986165676847726999854677209701953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (186648680639 : Int) * (1787718327793418285803718853161512073374436296785896771074409190477084090367969691288944960838210467340238042261935762105794153719985921 : Int) * (8875946614723939077475154219508045700370678911944318666113183565026115638368584463574060262834249875951188034811453253328644681986165676847726999854677209701953 : Int) = (333675267236800847193121147662286402469607895425440668583488693898963788431038990904221708266739507266855030104386633247217451129154926000305283519 : Int) * 2012374574913 * 4410683142877447907979801517569008459769067917161608730276391771924549246765364369624202275061816199840214163010657141457162294595646437481723918081 := rfl
  have hBridge32 : ((-q11EdgeS004G021082F01LogY) * q11EdgeS004G021082F01LogP6) = N3.frac (333675267236800847193121147662286402469607895425440668583488693898963788431038990904221708266739507266855030104386633247217451129154926000305283519) (8875946614723939077475154219508045700370678911944318666113183565026115638368584463574060262834249875951188034811453253328644681986165676847726999854677209701953) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2012374574913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2012374574913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4049651429756277448957569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-186648680639 : Int) * (-186648680639 : Int) * (4049651429756277448957569 : Int) = (34837729984279413448321 : Int) * 2012374574913 * 2012374574913 := rfl
  have hBridge37 : (q11EdgeS004G021082F01LogY * q11EdgeS004G021082F01LogY) = N3.frac (34837729984279413448321) (4049651429756277448957569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G021082F01LogY ^ 2) = (q11EdgeS004G021082F01LogY * q11EdgeS004G021082F01LogY) := pow_two q11EdgeS004G021082F01LogY
  have hBridge39 : (q11EdgeS004G021082F01LogY ^ 2) = N3.frac (34837729984279413448321) (4049651429756277448957569) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4049651429756277448957569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4049651429756277448957569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4049651429756277448957569 - (34837729984279413448321 : Int) * 1) * (4049651429756277448957569 : Int) = (4014813699771998035509248 : Int) * 1 * 4049651429756277448957569 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G021082F01LogY ^ 2)) = N3.frac (4014813699771998035509248) (4049651429756277448957569) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (8875946614723939077475154219508045700370678911944318666113183565026115638368584463574060262834249875951188034811453253328644681986165676847726999854677209701953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4049651429756277448957569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (8799589961100236613398410051628697505341733610555894723158485342630253869419047167382259405485218097882430648997475663762449773598787178744779105792088107646976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4014813699771998035509248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (333675267236800847193121147662286402469607895425440668583488693898963788431038990904221708266739507266855030104386633247217451129154926000305283519 : Int) * 4049651429756277448957569 * (8799589961100236613398410051628697505341733610555894723158485342630253869419047167382259405485218097882430648997475663762449773598787178744779105792088107646976 : Int) = (333675267236800847193121147662286402469607895425440668583488693898963788431038990904221708266739507266855030104386633247217451129154926000305283519 : Int) * 8875946614723939077475154219508045700370678911944318666113183565026115638368584463574060262834249875951188034811453253328644681986165676847726999854677209701953 * (4014813699771998035509248 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G021082F01LogY) * q11EdgeS004G021082F01LogP6) / ((1 : Rat) - (q11EdgeS004G021082F01LogY ^ 2))) = N3.frac (333675267236800847193121147662286402469607895425440668583488693898963788431038990904221708266739507266855030104386633247217451129154926000305283519) (8799589961100236613398410051628697505341733610555894723158485342630253869419047167382259405485218097882430648997475663762449773598787178744779105792088107646976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (8799589961100236613398410051628697505341733610555894723158485342630253869419047167382259405485218097882430648997475663762449773598787178744779105792088107646976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (4399794980550118306699205025814348752670866805277947361579242671315126934709523583691129702742609048941215324498737831881224886799393589372389552896044053823488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (333675267236800847193121147662286402469607895425440668583488693898963788431038990904221708266739507266855030104386633247217451129154926000305283519 : Int) * (4399794980550118306699205025814348752670866805277947361579242671315126934709523583691129702742609048941215324498737831881224886799393589372389552896044053823488 : Int) = (333675267236800847193121147662286402469607895425440668583488693898963788431038990904221708266739507266855030104386633247217451129154926000305283519 : Int) * 1 * 8799589961100236613398410051628697505341733610555894723158485342630253869419047167382259405485218097882430648997475663762449773598787178744779105792088107646976 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G021082F01LogY) * q11EdgeS004G021082F01LogP6) / ((1 : Rat) - (q11EdgeS004G021082F01LogY ^ 2)))) = N3.frac (333675267236800847193121147662286402469607895425440668583488693898963788431038990904221708266739507266855030104386633247217451129154926000305283519) (4399794980550118306699205025814348752670866805277947361579242671315126934709523583691129702742609048941215324498737831881224886799393589372389552896044053823488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS004G021082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS004G021082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G021082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G021082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((456431473569 : Int) * 1099511627776 - (912862947137 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G021082F01LogUp - q11EdgeS004G021082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (912862947137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (912862947137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (912862947137 : Int) = (1 : Int) * 1099511627776 * (912862947137 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G021082F01LogUp - q11EdgeS004G021082F01LogDown) / q11EdgeS004G021082F01LogDown) = N3.frac (1) (912862947137) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (93759494721482959665484562169387634406411620894155721498901629248100892930097451965537566803680459149209847292135478521589603670729725305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (4399794980550118306699205025814348752670866805277947361579242671315126934709523583691129702742609048941215324498737831881224886799393589372389552896044053823488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1693921067511795548079193934938524269778283720032009734208008428456323869863166579721084935555904483842367899932014065274271581417766531908369977864976960722042880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-17442606555478309715682083050594885660058538339434909355857912901439798667516494354484301755715700080598557307630582118695275326863503016 : Int) * 4399794980550118306699205025814348752670866805277947361579242671315126934709523583691129702742609048941215324498737831881224886799393589372389552896044053823488 - (333675267236800847193121147662286402469607895425440668583488693898963788431038990904221708266739507266855030104386633247217451129154926000305283519 : Int) * 93759494721482959665484562169387634406411620894155721498901629248100892930097451965537566803680459149209847292135478521589603670729725305) * (1693921067511795548079193934938524269778283720032009734208008428456323869863166579721084935555904483842367899932014065274271581417766531908369977864976960722042880 : Int) = (-315129670914130772002824605447462486151247296496649698663318376465853554945254072872403215009471887904577873518848536783126841163715670466693221225014331881668671 : Int) * 93759494721482959665484562169387634406411620894155721498901629248100892930097451965537566803680459149209847292135478521589603670729725305 * 4399794980550118306699205025814348752670866805277947361579242671315126934709523583691129702742609048941215324498737831881224886799393589372389552896044053823488 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G021082F01LogY * q11EdgeS004G021082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G021082F01LogY) * q11EdgeS004G021082F01LogP6) / ((1 : Rat) - (q11EdgeS004G021082F01LogY ^ 2))))) = N3.frac (-315129670914130772002824605447462486151247296496649698663318376465853554945254072872403215009471887904577873518848536783126841163715670466693221225014331881668671) (1693921067511795548079193934938524269778283720032009734208008428456323869863166579721084935555904483842367899932014065274271581417766531908369977864976960722042880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G021082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1693921067511795548079193934938524269778283720032009734208008428456323869863166579721084935555904483842367899932014065274271581417766531908369977864976960722042880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (161544901610545687492293733114101817109897968295289014263916819425232302652660997364147656970587204345928945534898191955020101682449963751637456690309234688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-315129670914130772002824605447462486151247296496649698663318376465853554945254072872403215009471887904577873518848536783126841163715670466693221225014331881668671 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 1693921067511795548079193934938524269778283720032009734208008428456323869863166579721084935555904483842367899932014065274271581417766531908369977864976960722042880) * (161544901610545687492293733114101817109897968295289014263916819425232302652660997364147656970587204345928945534898191955020101682449963751637456690309234688000000000000000000000 : Int) = (417844464991898027100680864631776160179010963733787419103064908313647637839259170290644858475504095133719195208396140156095761095784908866979427909094562098219140502990324468209 : Int) * 1693921067511795548079193934938524269778283720032009734208008428456323869863166579721084935555904483842367899932014065274271581417766531908369977864976960722042880 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G021082F01LogY * q11EdgeS004G021082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G021082F01LogY) * q11EdgeS004G021082F01LogP6) / ((1 : Rat) - (q11EdgeS004G021082F01LogY ^ 2))))) + ((q11EdgeS004G021082F01LogK : Rat) * L2.lo)) = N3.frac (417844464991898027100680864631776160179010963733787419103064908313647637839259170290644858475504095133719195208396140156095761095784908866979427909094562098219140502990324468209) (161544901610545687492293733114101817109897968295289014263916819425232302652660997364147656970587204345928945534898191955020101682449963751637456690309234688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (93759494721482959665484562169387634406411620894155721498901629248100892930097451965537566803680459149209847292135478521589603670729725305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (4399794980550118306699205025814348752670866805277947361579242671315126934709523583691129702742609048941215324498737831881224886799393589372389552896044053823488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1693921067511795548079193934938524269778283720032009734208008428456323869863166579721084935555904483842367899932014065274271581417766531908369977864976960722042880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-17442606555478309715682083050594885660058538339434909355857912901439798667516494354484301755715700080598557307630582118695275326863503016 : Int) * 4399794980550118306699205025814348752670866805277947361579242671315126934709523583691129702742609048941215324498737831881224886799393589372389552896044053823488 + (333675267236800847193121147662286402469607895425440668583488693898963788431038990904221708266739507266855030104386633247217451129154926000305283519 : Int) * 93759494721482959665484562169387634406411620894155721498901629248100892930097451965537566803680459149209847292135478521589603670729725305) * (1693921067511795548079193934938524269778283720032009734208008428456323869863166579721084935555904483842367899932014065274271581417766531908369977864976960722042880 : Int) = (-315129670913873842047052268795123782867547335966748100583840787151044268650951870755311314986475637189212484098253058409946463456115313029323771931994096813359041 : Int) * 93759494721482959665484562169387634406411620894155721498901629248100892930097451965537566803680459149209847292135478521589603670729725305 * 4399794980550118306699205025814348752670866805277947361579242671315126934709523583691129702742609048941215324498737831881224886799393589372389552896044053823488 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G021082F01LogY * q11EdgeS004G021082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G021082F01LogY) * q11EdgeS004G021082F01LogP6) / ((1 : Rat) - (q11EdgeS004G021082F01LogY ^ 2))))) = N3.frac (-315129670913873842047052268795123782867547335966748100583840787151044268650951870755311314986475637189212484098253058409946463456115313029323771931994096813359041) (1693921067511795548079193934938524269778283720032009734208008428456323869863166579721084935555904483842367899932014065274271581417766531908369977864976960722042880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1693921067511795548079193934938524269778283720032009734208008428456323869863166579721084935555904483842367899932014065274271581417766531908369977864976960722042880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (912862947137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1693921067511795548079193934938524269778283720032009734208008428456323869863166579721084935555904483842367899932014065274271581417766531908369977864976960722042880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-315129670913873842047052268795123782867547335966748100583840787151044268650951870755311314986475637189212484098253058409946463456115313029323771931994096813359041 : Int) * 912862947137 + (1 : Int) * 1693921067511795548079193934938524269778283720032009734208008428456323869863166579721084935555904483842367899932014065274271581417766531908369977864976960722042880) * (1693921067511795548079193934938524269778283720032009734208008428456323869863166579721084935555904483842367899932014065274271581417766531908369977864976960722042880 : Int) = (-315129670912018228263160154637831807366443418747368347337073303291935609769479669207950805273802749936051009323048664167259546671852226949685002522068798828068801 : Int) * 1693921067511795548079193934938524269778283720032009734208008428456323869863166579721084935555904483842367899932014065274271581417766531908369977864976960722042880 * 912862947137 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G021082F01LogY * q11EdgeS004G021082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G021082F01LogY) * q11EdgeS004G021082F01LogP6) / ((1 : Rat) - (q11EdgeS004G021082F01LogY ^ 2))))) + ((q11EdgeS004G021082F01LogUp - q11EdgeS004G021082F01LogDown) / q11EdgeS004G021082F01LogDown)) = N3.frac (-315129670912018228263160154637831807366443418747368347337073303291935609769479669207950805273802749936051009323048664167259546671852226949685002522068798828068801) (1693921067511795548079193934938524269778283720032009734208008428456323869863166579721084935555904483842367899932014065274271581417766531908369977864976960722042880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G021082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1693921067511795548079193934938524269778283720032009734208008428456323869863166579721084935555904483842367899932014065274271581417766531908369977864976960722042880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (161544901610545687492293733114101817109897968295289014263916819425232302652660997364147656970587204345928945534898191955020101682449963751637456690309234688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-315129670912018228263160154637831807366443418747368347337073303291935609769479669207950805273802749936051009323048664167259546671852226949685002522068798828068801 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 1693921067511795548079193934938524269778283720032009734208008428456323869863166579721084935555904483842367899932014065274271581417766531908369977864976960722042880) * (161544901610545687492293733114101817109897968295289014263916819425232302652660997364147656970587204345928945534898191955020101682449963751637456690309234688000000000000000000000 : Int) = (417844464992099494972007324047181229623392739922545835126830301385208114534568469509612077371904718864131793240205326190416283985073954179680205442493819680047577346047948125711 : Int) * 1693921067511795548079193934938524269778283720032009734208008428456323869863166579721084935555904483842367899932014065274271581417766531908369977864976960722042880 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G021082F01LogY * q11EdgeS004G021082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G021082F01LogY) * q11EdgeS004G021082F01LogP6) / ((1 : Rat) - (q11EdgeS004G021082F01LogY ^ 2))))) + ((q11EdgeS004G021082F01LogUp - q11EdgeS004G021082F01LogDown) / q11EdgeS004G021082F01LogDown)) + ((q11EdgeS004G021082F01LogK : Rat) * L2.hi)) = N3.frac (417844464992099494972007324047181229623392739922545835126830301385208114534568469509612077371904718864131793240205326190416283985073954179680205442493819680047577346047948125711) (161544901610545687492293733114101817109897968295289014263916819425232302652660997364147656970587204345928945534898191955020101682449963751637456690309234688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (161544901610545687492293733114101817109897968295289014263916819425232302652660997364147656970587204345928945534898191955020101682449963751637456690309234688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2843945202108 : Int) * 161544901610545687492293733114101817109897968295289014263916819425232302652660997364147656970587204345928945534898191955020101682449963751637456690309234688000000000000000000000 ≤ (417844464991898027100680864631776160179010963733787419103064908313647637839259170290644858475504095133719195208396140156095761095784908866979427909094562098219140502990324468209 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 113316509833470795493208246996426393882816012493801378530088074368977091412343790755375587607961752226976918540866286862205602460505953569212917139876842898543051618879153373184 rfl
  have hInt115 : (417844464991898027100680864631776160179010963733787419103064908313647637839259170290644858475504095133719195208396140156095761095784908866979427909094562098219140502990324468209 : Int) * 1099511627776 < ((2843945202108 : Int)+1) * 161544901610545687492293733114101817109897968295289014263916819425232302652660997364147656970587204345928945534898191955020101682449963751637456690309234688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48228391777074891999085486117675423227081955801487635733828745056255211240317206608772069362625452118952026994031905092814499221944010182424539550432391789456948381120846626815 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G021082F01LogY * q11EdgeS004G021082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G021082F01LogY) * q11EdgeS004G021082F01LogP6) / ((1 : Rat) - (q11EdgeS004G021082F01LogY ^ 2))))) + ((q11EdgeS004G021082F01LogK : Rat) * L2.lo))) = N3.frac (2843945202108) 1099511627776 := root129_rdn_cert (2843945202108 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (161544901610545687492293733114101817109897968295289014263916819425232302652660997364147656970587204345928945534898191955020101682449963751637456690309234688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2843945202111 : Int)-1) * 161544901610545687492293733114101817109897968295289014263916819425232302652660997364147656970587204345928945534898191955020101682449963751637456690309234688000000000000000000000 < (417844464992099494972007324047181229623392739922545835126830301385208114534568469509612077371904718864131793240205326190416283985073954179680205442493819680047577346047948125711 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11742973759100528639450055962749394954903510612912186850186619204553254143514098392236378914436401586810990296434227077830246228260858634605914065352485198441484245309887348735 rfl
  have hInt119 : (417844464992099494972007324047181229623392739922545835126830301385208114534568469509612077371904718864131793240205326190416283985073954179680205442493819680047577346047948125711 : Int) * 1099511627776 ≤ (2843945202111 : Int) * 161544901610545687492293733114101817109897968295289014263916819425232302652660997364147656970587204345928945534898191955020101682449963751637456690309234688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 149801927851445158852843677151352422154994457682376827413730200220679048509146898971911278056150802759117955238463964877189855454189105117031542624956749489558515754690112651264 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G021082F01LogY * q11EdgeS004G021082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G021082F01LogY) * q11EdgeS004G021082F01LogP6) / ((1 : Rat) - (q11EdgeS004G021082F01LogY ^ 2))))) + ((q11EdgeS004G021082F01LogUp - q11EdgeS004G021082F01LogDown) / q11EdgeS004G021082F01LogDown)) + ((q11EdgeS004G021082F01LogK : Rat) * L2.hi))) = N3.frac (2843945202111) 1099511627776 := root129_rup_cert (2843945202111 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G021082F01LogPositive.lo = N3.frac (710986300527) (274877906944) := rfl
  have hBridge122 : q11EdgeS004G021082F01LogPositive.hi = N3.frac (2843945202111) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2843945202108 : Int) * 274877906944 = (710986300527 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G021082F01LogY * q11EdgeS004G021082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G021082F01LogY) * q11EdgeS004G021082F01LogP6) / ((1 : Rat) - (q11EdgeS004G021082F01LogY ^ 2))))) + ((q11EdgeS004G021082F01LogK : Rat) * L2.lo))) = q11EdgeS004G021082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2843945202111 : Int) * 1099511627776 = (2843945202111 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G021082F01LogY * q11EdgeS004G021082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G021082F01LogY) * q11EdgeS004G021082F01LogP6) / ((1 : Rat) - (q11EdgeS004G021082F01LogY ^ 2))))) + ((q11EdgeS004G021082F01LogUp - q11EdgeS004G021082F01LogDown) / q11EdgeS004G021082F01LogDown)) + ((q11EdgeS004G021082F01LogK : Rat) * L2.hi))) = q11EdgeS004G021082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G021082F01LogValue : QI := ⟨((710986300527 : Rat) / 274877906944), ((2843945202111 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G021082F01LogValue_exact : logI q11EdgeS004G021082F01LogArgument = q11EdgeS004G021082F01LogValue := by
  refine q11LogI082_exact q11EdgeS004G021082F01LogArgument q11EdgeS004G021082F01LogK q11EdgeS004G021082F01LogPositive q11EdgeS004G021082F01LogValue q11EdgeS004G021082F01LogK_exact q11EdgeS004G021082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G021082F01LogArgument = N3.frac (27789765342391338105734889804160447536924521) (2091987782978873614109490186272388025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2091987782978873614109490186272388025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2091987782978873614109490186272388024999999 rfl
  have hInt7 : (0 : Int) * 2091987782978873614109490186272388025000000 < (27789765342391338105734889804160447536924521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27789765342391338105734889804160447536924520 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G021082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G021082F01LogPositive.lo = N3.frac (710986300527) (274877906944) := rfl
  have hBridge10 : q11EdgeS004G021082F01LogPositive.hi = N3.frac (2843945202111) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G021082F01LogValue.lo = N3.frac (710986300527) (274877906944) := rfl
  have hBridge12 : q11EdgeS004G021082F01LogValue.hi = N3.frac (2843945202111) (1099511627776) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (710986300527 : Int) * 274877906944 = (710986300527 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS004G021082F01LogPositive.lo = q11EdgeS004G021082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2843945202111 : Int) * 1099511627776 = (2843945202111 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G021082F01LogPositive.hi = q11EdgeS004G021082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G021082F01AtanMagnitude : Rat := ((5148060975422639959789 : Rat) / 1134563147525000000000)
def q11EdgeS004G021082F01AtanReduced : Rat := ((1134563147525000000000 : Rat) / 5148060975422639959789)
def q11EdgeS004G021082F01AtanRatio : Rat := ((-609808385322639959789 : Rat) / 21726807049215559839156)
def q11EdgeS004G021082F01AtanDown : Rat := ((-30860098719 : Rat) / 1099511627776)
def q11EdgeS004G021082F01AtanUp : Rat := ((-15430049359 : Rat) / 549755813888)
def q11EdgeS004G021082F01AtanIndex : Nat := 1
theorem q11EdgeS004G021082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G021082F01AtanArgument = q11EdgeS004G021082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS004G021082F01AtanArgument = N3.frac (5148060975422639959789) (1134563147525000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1134563147525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1134563147524999999999 rfl
  have hInt5 : (0 : Int) * 1134563147525000000000 ≤ (5148060975422639959789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5148060975422639959789 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G021082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G021082F01AtanMagnitude = N3.frac (5148060975422639959789) (1134563147525000000000) := rfl
  have hInt8 : (1134563147525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1134563147525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5148060975422639959789 : Int) * 1134563147525000000000 = (5148060975422639959789 : Int) * 1134563147525000000000 := rfl
  have hBridge11 : q11EdgeS004G021082F01AtanArgument = q11EdgeS004G021082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G021082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS004G021082F01AtanMagnitude = q11EdgeS004G021082F01AtanReduced := by
  have hBridge1 : q11EdgeS004G021082F01AtanMagnitude = N3.frac (5148060975422639959789) (1134563147525000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1134563147525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1134563147524999999999 rfl
  have hInt5 : (1 : Int) * 1134563147525000000000 < (5148060975422639959789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4013497827897639959788 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G021082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1134563147525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5148060975422639959789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5148060975422639959789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1134563147525000000000 * (5148060975422639959789 : Int) = (1134563147525000000000 : Int) * 1 * (5148060975422639959789 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G021082F01AtanMagnitude) = N3.frac (1134563147525000000000) (5148060975422639959789) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G021082F01AtanReduced = N3.frac (1134563147525000000000) (5148060975422639959789) := rfl
  have hInt14 : (5148060975422639959789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5148060975422639959789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1134563147525000000000 : Int) * 5148060975422639959789 = (1134563147525000000000 : Int) * 5148060975422639959789 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G021082F01AtanMagnitude) = q11EdgeS004G021082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G021082F01AtanIndex_exact : atIdx q11EdgeS004G021082F01AtanReduced = q11EdgeS004G021082F01AtanIndex := by
  have hBridge1 : q11EdgeS004G021082F01AtanReduced = N3.frac (1134563147525000000000) (5148060975422639959789) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (5148060975422639959789 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5148060975422639959788 rfl
  have hInt12 : (1 : Int) * 5148060975422639959789 ≤ (1134563147525000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3928444204777360040211 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G021082F01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (5148060975422639959789 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5148060975422639959788 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (1134563147525000000000 : Int) * 8 < (3 : Int) * 5148060975422639959789 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6367677746067919879366 rfl
  have hBridge25 : q11EdgeS004G021082F01AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G021082F01AtanIndex]
theorem q11EdgeS004G021082F01AtanRatio_exact : (q11EdgeS004G021082F01AtanReduced - (q11EdgeS004G021082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS004G021082F01AtanReduced * ((q11EdgeS004G021082F01AtanIndex : Rat) / 4)) = q11EdgeS004G021082F01AtanRatio := by
  have hBridge1 : q11EdgeS004G021082F01AtanReduced = N3.frac (1134563147525000000000) (5148060975422639959789) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G021082F01AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G021082F01AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G021082F01AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G021082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5148060975422639959789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (20592243901690559839156 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1134563147525000000000 : Int) * 4 - (1 : Int) * 5148060975422639959789) * (20592243901690559839156 : Int) = (-609808385322639959789 : Int) * 5148060975422639959789 * 4 := rfl
  have hBridge16 : (q11EdgeS004G021082F01AtanReduced - ((q11EdgeS004G021082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (-609808385322639959789) (20592243901690559839156) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5148060975422639959789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5148060975422639959789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1134563147525000000000 : Int) * (1 : Int) * (5148060975422639959789 : Int) = (283640786881250000000 : Int) * 5148060975422639959789 * 4 := rfl
  have hBridge22 : (q11EdgeS004G021082F01AtanReduced * ((q11EdgeS004G021082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (283640786881250000000) (5148060975422639959789) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5148060975422639959789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5148060975422639959789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 5148060975422639959789 + (283640786881250000000 : Int) * 1) * (5148060975422639959789 : Int) = (5431701762303889959789 : Int) * 1 * 5148060975422639959789 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G021082F01AtanReduced * ((q11EdgeS004G021082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (5431701762303889959789) (5148060975422639959789) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (20592243901690559839156 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (5148060975422639959789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21726807049215559839156 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5431701762303889959789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-609808385322639959789 : Int) * 5148060975422639959789 * (21726807049215559839156 : Int) = (-609808385322639959789 : Int) * 20592243901690559839156 * (5431701762303889959789 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G021082F01AtanReduced - ((q11EdgeS004G021082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G021082F01AtanReduced * ((q11EdgeS004G021082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-609808385322639959789) (21726807049215559839156) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G021082F01AtanRatio = N3.frac (-609808385322639959789) (21726807049215559839156) := rfl
  have hInt35 : (21726807049215559839156 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (21726807049215559839156 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-609808385322639959789 : Int) * 21726807049215559839156 = (-609808385322639959789 : Int) * 21726807049215559839156 := rfl
  have hBridge38 : ((q11EdgeS004G021082F01AtanReduced - ((q11EdgeS004G021082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G021082F01AtanReduced * ((q11EdgeS004G021082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G021082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G021082F01AtanDown_exact : rdn q11EdgeS004G021082F01AtanRatio = q11EdgeS004G021082F01AtanDown := by
  have hBridge1 : q11EdgeS004G021082F01AtanRatio = N3.frac (-609808385322639959789) (21726807049215559839156) := rfl
  have hInt2 : 0 < (21726807049215559839156 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-30860098719 : Int) * 21726807049215559839156 ≤ (-609808385322639959789 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9907179014019346141900 rfl
  have hInt4 : (-609808385322639959789 : Int) * 1099511627776 < ((-30860098719 : Int)+1) * 21726807049215559839156 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11819628035196213697255 rfl
  have hBridge5 : (rdn q11EdgeS004G021082F01AtanRatio) = N3.frac (-30860098719) 1099511627776 := root129_rdn_cert (-30860098719 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G021082F01AtanDown = N3.frac (-30860098719) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-30860098719 : Int) * 1099511627776 = (-30860098719 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G021082F01AtanRatio) = q11EdgeS004G021082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G021082F01AtanUp_exact : rup q11EdgeS004G021082F01AtanRatio = q11EdgeS004G021082F01AtanUp := by
  have hBridge1 : q11EdgeS004G021082F01AtanRatio = N3.frac (-609808385322639959789) (21726807049215559839156) := rfl
  have hInt2 : 0 < (21726807049215559839156 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-30860098718 : Int)-1) * 21726807049215559839156 < (-609808385322639959789 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9907179014019346141899 rfl
  have hInt4 : (-609808385322639959789 : Int) * 1099511627776 ≤ (-30860098718 : Int) * 21726807049215559839156 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11819628035196213697256 rfl
  have hBridge5 : (rup q11EdgeS004G021082F01AtanRatio) = N3.frac (-30860098718) 1099511627776 := root129_rup_cert (-30860098718 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G021082F01AtanUp = N3.frac (-15430049359) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-30860098718 : Int) * 549755813888 = (-15430049359 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G021082F01AtanRatio) = q11EdgeS004G021082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G021082F01AtanH0 : Rat := ((993905270966867691637017319786453643437913269002239627510926978960614614015524420753443355055103996329200651152015198758557 : Rat) / (385 * 2 ^ 400))
def q11EdgeS004G021082F01AtanH1 : Rat := ((821966535444165269318774587482674278780622484079858164311692982496456086106451176131584405056619369 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS004G021082F01AtanH2 : Rat := ((135970718847981082580223205541125302684928708923740045346908634475894318877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS004G021082F01AtanH3 : Rat := ((16066674217387282838859016418802505841790825776775 : Rat) / (77 * 2 ^ 160))
def q11EdgeS004G021082F01AtanH4 : Rat := ((13289612904524403092799287 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G021082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G021082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G021082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G021082F01AtanP1 : Rat := ((952345692946425440961 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G021082F01AtanP2 : Rat := ((906962318873607247892538495322223296603521 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G021082F01AtanP3 : Rat := ((863741658043982367605399947375702891759404075652426456010223681 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G021082F01AtanP4 : Rat := ((822580647856590833903624280813726801278826576005547280146092342955830668014669597441 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G021082F01AtanP5 : Rat := ((783381137087304566848463166486939292608028460276090981258144040042571529148250466048141446346818782180801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G021082F01AtanP6 : Rat := ((746049651840567770238441729258981263988351226011119119846883495192612652055933561364456783106328032527860485924313595653189761 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G021082F01AtanH6_exact : hsum (-q11EdgeS004G021082F01AtanDown ^ 2) 6 0 = q11EdgeS004G021082F01AtanH6 := by
  have hBridge1 : q11EdgeS004G021082F01AtanDown = N3.frac (-30860098719) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-30860098719 : Int) * (-30860098719 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (952345692946425440961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G021082F01AtanDown * q11EdgeS004G021082F01AtanDown) = N3.frac (952345692946425440961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082F01AtanDown ^ 2) = (q11EdgeS004G021082F01AtanDown * q11EdgeS004G021082F01AtanDown) := pow_two q11EdgeS004G021082F01AtanDown
  have hBridge8 : (q11EdgeS004G021082F01AtanDown ^ 2) = N3.frac (952345692946425440961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G021082F01AtanDown ^ 2)) = N3.frac (-952345692946425440961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (952345692946425440961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G021082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G021082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G021082F01AtanH5_exact : hsum (-q11EdgeS004G021082F01AtanDown ^ 2) 5 1 = q11EdgeS004G021082F01AtanH5 := by
  have hBridge1 : q11EdgeS004G021082F01AtanDown = N3.frac (-30860098719) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-30860098719 : Int) * (-30860098719 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (952345692946425440961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G021082F01AtanDown * q11EdgeS004G021082F01AtanDown) = N3.frac (952345692946425440961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082F01AtanDown ^ 2) = (q11EdgeS004G021082F01AtanDown * q11EdgeS004G021082F01AtanDown) := pow_two q11EdgeS004G021082F01AtanDown
  have hBridge8 : (q11EdgeS004G021082F01AtanDown ^ 2) = N3.frac (952345692946425440961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G021082F01AtanDown ^ 2)) = N3.frac (-952345692946425440961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (952345692946425440961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G021082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G021082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-952345692946425440961 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G021082F01AtanDown ^ 2)) * q11EdgeS004G021082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G021082F01AtanDown ^ 2)) * q11EdgeS004G021082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G021082F01AtanDown ^ 2)) * q11EdgeS004G021082F01AtanH6)) = q11EdgeS004G021082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G021082F01AtanDown ^ 2) 5 0 q11EdgeS004G021082F01AtanH6 q11EdgeS004G021082F01AtanH5 q11EdgeS004G021082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_7c1e7e29c67db266 : q11EdgeS004G021082F01AtanH4 = N3.frac (13289612904524403092799287) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G021082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082F01AtanH4_exact : hsum (-q11EdgeS004G021082F01AtanDown ^ 2) 4 2 = q11EdgeS004G021082F01AtanH4 := by
  have hBridge1 : q11EdgeS004G021082F01AtanDown = N3.frac (-30860098719) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-30860098719 : Int) * (-30860098719 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (952345692946425440961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G021082F01AtanDown * q11EdgeS004G021082F01AtanDown) = N3.frac (952345692946425440961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082F01AtanDown ^ 2) = (q11EdgeS004G021082F01AtanDown * q11EdgeS004G021082F01AtanDown) := pow_two q11EdgeS004G021082F01AtanDown
  have hBridge8 : (q11EdgeS004G021082F01AtanDown ^ 2) = N3.frac (952345692946425440961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G021082F01AtanDown ^ 2)) = N3.frac (-952345692946425440961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (952345692946425440961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G021082F01AtanH4 = N3.frac (13289612904524403092799287) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7c1e7e29c67db266
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G021082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-952345692946425440961 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-952345692946425440961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G021082F01AtanDown ^ 2)) * q11EdgeS004G021082F01AtanH5) = N3.frac (-952345692946425440961) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-952345692946425440961 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13289612904524403092799287 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G021082F01AtanDown ^ 2)) * q11EdgeS004G021082F01AtanH5)) = N3.frac (13289612904524403092799287) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13289612904524403092799287 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13289612904524403092799287 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G021082F01AtanDown ^ 2)) * q11EdgeS004G021082F01AtanH5)) = q11EdgeS004G021082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G021082F01AtanDown ^ 2) 4 1 q11EdgeS004G021082F01AtanH5 q11EdgeS004G021082F01AtanH4 q11EdgeS004G021082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_0034dc4d84218985 : q11EdgeS004G021082F01AtanH3 = N3.frac (16066674217387282838859016418802505841790825776775) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G021082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082F01AtanH3_exact : hsum (-q11EdgeS004G021082F01AtanDown ^ 2) 3 3 = q11EdgeS004G021082F01AtanH3 := by
  have hBridge1 : q11EdgeS004G021082F01AtanDown = N3.frac (-30860098719) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-30860098719 : Int) * (-30860098719 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (952345692946425440961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G021082F01AtanDown * q11EdgeS004G021082F01AtanDown) = N3.frac (952345692946425440961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082F01AtanDown ^ 2) = (q11EdgeS004G021082F01AtanDown * q11EdgeS004G021082F01AtanDown) := pow_two q11EdgeS004G021082F01AtanDown
  have hBridge8 : (q11EdgeS004G021082F01AtanDown ^ 2) = N3.frac (952345692946425440961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G021082F01AtanDown ^ 2)) = N3.frac (-952345692946425440961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (952345692946425440961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G021082F01AtanH3 = N3.frac (16066674217387282838859016418802505841790825776775) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0034dc4d84218985
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G021082F01AtanH4 = N3.frac (13289612904524403092799287) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7c1e7e29c67db266
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-952345692946425440961 : Int) * (13289612904524403092799287 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-1406256178949894483073820153801053489204599423 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G021082F01AtanDown ^ 2)) * q11EdgeS004G021082F01AtanH4) = N3.frac (-1406256178949894483073820153801053489204599423) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-1406256178949894483073820153801053489204599423 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16066674217387282838859016418802505841790825776775 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G021082F01AtanDown ^ 2)) * q11EdgeS004G021082F01AtanH4)) = N3.frac (16066674217387282838859016418802505841790825776775) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16066674217387282838859016418802505841790825776775 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16066674217387282838859016418802505841790825776775 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G021082F01AtanDown ^ 2)) * q11EdgeS004G021082F01AtanH4)) = q11EdgeS004G021082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G021082F01AtanDown ^ 2) 3 2 q11EdgeS004G021082F01AtanH4 q11EdgeS004G021082F01AtanH3 q11EdgeS004G021082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_247c68a3fcdf8e44 : q11EdgeS004G021082F01AtanH2 = N3.frac (135970718847981082580223205541125302684928708923740045346908634475894318877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G021082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082F01AtanH2_exact : hsum (-q11EdgeS004G021082F01AtanDown ^ 2) 2 4 = q11EdgeS004G021082F01AtanH2 := by
  have hBridge1 : q11EdgeS004G021082F01AtanDown = N3.frac (-30860098719) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-30860098719 : Int) * (-30860098719 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (952345692946425440961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G021082F01AtanDown * q11EdgeS004G021082F01AtanDown) = N3.frac (952345692946425440961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082F01AtanDown ^ 2) = (q11EdgeS004G021082F01AtanDown * q11EdgeS004G021082F01AtanDown) := pow_two q11EdgeS004G021082F01AtanDown
  have hBridge8 : (q11EdgeS004G021082F01AtanDown ^ 2) = N3.frac (952345692946425440961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G021082F01AtanDown ^ 2)) = N3.frac (-952345692946425440961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (952345692946425440961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G021082F01AtanH2 = N3.frac (135970718847981082580223205541125302684928708923740045346908634475894318877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_247c68a3fcdf8e44
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G021082F01AtanH3 = N3.frac (16066674217387282838859016418802505841790825776775) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0034dc4d84218985
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-952345692946425440961 : Int) * (16066674217387282838859016418802505841790825776775 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-15301027990902159538140403215884606757510227136522885691008604727480775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G021082F01AtanDown ^ 2)) * q11EdgeS004G021082F01AtanH3) = N3.frac (-15301027990902159538140403215884606757510227136522885691008604727480775) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-15301027990902159538140403215884606757510227136522885691008604727480775 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135970718847981082580223205541125302684928708923740045346908634475894318877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G021082F01AtanDown ^ 2)) * q11EdgeS004G021082F01AtanH3)) = N3.frac (135970718847981082580223205541125302684928708923740045346908634475894318877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135970718847981082580223205541125302684928708923740045346908634475894318877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135970718847981082580223205541125302684928708923740045346908634475894318877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G021082F01AtanDown ^ 2)) * q11EdgeS004G021082F01AtanH3)) = q11EdgeS004G021082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G021082F01AtanDown ^ 2) 2 3 q11EdgeS004G021082F01AtanH3 q11EdgeS004G021082F01AtanH2 q11EdgeS004G021082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e487db605e673c33 : q11EdgeS004G021082F01AtanH1 = N3.frac (821966535444165269318774587482674278780622484079858164311692982496456086106451176131584405056619369) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G021082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082F01AtanH1_exact : hsum (-q11EdgeS004G021082F01AtanDown ^ 2) 1 5 = q11EdgeS004G021082F01AtanH1 := by
  have hBridge1 : q11EdgeS004G021082F01AtanDown = N3.frac (-30860098719) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-30860098719 : Int) * (-30860098719 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (952345692946425440961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G021082F01AtanDown * q11EdgeS004G021082F01AtanDown) = N3.frac (952345692946425440961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082F01AtanDown ^ 2) = (q11EdgeS004G021082F01AtanDown * q11EdgeS004G021082F01AtanDown) := pow_two q11EdgeS004G021082F01AtanDown
  have hBridge8 : (q11EdgeS004G021082F01AtanDown ^ 2) = N3.frac (952345692946425440961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G021082F01AtanDown ^ 2)) = N3.frac (-952345692946425440961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (952345692946425440961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G021082F01AtanH1 = N3.frac (821966535444165269318774587482674278780622484079858164311692982496456086106451176131584405056619369) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e487db605e673c33
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G021082F01AtanH2 = N3.frac (135970718847981082580223205541125302684928708923740045346908634475894318877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_247c68a3fcdf8e44
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-952345692946425440961 : Int) * (135970718847981082580223205541125302684928708923740045346908634475894318877 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-129491128461704134436256464201095113806252342484384039306012171699502773031811875751999471320797 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G021082F01AtanDown ^ 2)) * q11EdgeS004G021082F01AtanH2) = N3.frac (-129491128461704134436256464201095113806252342484384039306012171699502773031811875751999471320797) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-129491128461704134436256464201095113806252342484384039306012171699502773031811875751999471320797 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (821966535444165269318774587482674278780622484079858164311692982496456086106451176131584405056619369 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G021082F01AtanDown ^ 2)) * q11EdgeS004G021082F01AtanH2)) = N3.frac (821966535444165269318774587482674278780622484079858164311692982496456086106451176131584405056619369) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (821966535444165269318774587482674278780622484079858164311692982496456086106451176131584405056619369 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (821966535444165269318774587482674278780622484079858164311692982496456086106451176131584405056619369 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G021082F01AtanDown ^ 2)) * q11EdgeS004G021082F01AtanH2)) = q11EdgeS004G021082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G021082F01AtanDown ^ 2) 1 4 q11EdgeS004G021082F01AtanH2 q11EdgeS004G021082F01AtanH1 q11EdgeS004G021082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_61bd34e5b7d82f49 : q11EdgeS004G021082F01AtanH0 = N3.frac (993905270966867691637017319786453643437913269002239627510926978960614614015524420753443355055103996329200651152015198758557) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G021082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082F01AtanH0_exact : hsum (-q11EdgeS004G021082F01AtanDown ^ 2) 0 6 = q11EdgeS004G021082F01AtanH0 := by
  have hBridge1 : q11EdgeS004G021082F01AtanDown = N3.frac (-30860098719) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-30860098719 : Int) * (-30860098719 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (952345692946425440961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G021082F01AtanDown * q11EdgeS004G021082F01AtanDown) = N3.frac (952345692946425440961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082F01AtanDown ^ 2) = (q11EdgeS004G021082F01AtanDown * q11EdgeS004G021082F01AtanDown) := pow_two q11EdgeS004G021082F01AtanDown
  have hBridge8 : (q11EdgeS004G021082F01AtanDown ^ 2) = N3.frac (952345692946425440961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G021082F01AtanDown ^ 2)) = N3.frac (-952345692946425440961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (952345692946425440961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G021082F01AtanH0 = N3.frac (993905270966867691637017319786453643437913269002239627510926978960614614015524420753443355055103996329200651152015198758557) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_61bd34e5b7d82f49
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G021082F01AtanH1 = N3.frac (821966535444165269318774587482674278780622484079858164311692982496456086106451176131584405056619369) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e487db605e673c33
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-952345692946425440961 : Int) * (821966535444165269318774587482674278780622484079858164311692982496456086106451176131584405056619369 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-260932096592115380511561434705928179023461237011424928876873307534720460959439178970105957749068773622070057492586191203 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G021082F01AtanDown ^ 2)) * q11EdgeS004G021082F01AtanH1) = N3.frac (-260932096592115380511561434705928179023461237011424928876873307534720460959439178970105957749068773622070057492586191203) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-260932096592115380511561434705928179023461237011424928876873307534720460959439178970105957749068773622070057492586191203 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993905270966867691637017319786453643437913269002239627510926978960614614015524420753443355055103996329200651152015198758557 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G021082F01AtanDown ^ 2)) * q11EdgeS004G021082F01AtanH1)) = N3.frac (993905270966867691637017319786453643437913269002239627510926978960614614015524420753443355055103996329200651152015198758557) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993905270966867691637017319786453643437913269002239627510926978960614614015524420753443355055103996329200651152015198758557 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993905270966867691637017319786453643437913269002239627510926978960614614015524420753443355055103996329200651152015198758557 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G021082F01AtanDown ^ 2)) * q11EdgeS004G021082F01AtanH1)) = q11EdgeS004G021082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G021082F01AtanDown ^ 2) 0 5 q11EdgeS004G021082F01AtanH1 q11EdgeS004G021082F01AtanH0 q11EdgeS004G021082F01AtanH1_exact hBridge33
theorem q11EdgeS004G021082F01AtanP0_exact : (q11EdgeS004G021082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G021082F01AtanP0 := by
  have hBridge1 : q11EdgeS004G021082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G021082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b25ebf73d40d78ad : q11EdgeS004G021082F01AtanP1 = N3.frac (952345692946425440961) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G021082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082F01AtanP1_exact : (q11EdgeS004G021082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G021082F01AtanP1 := by
  have hBridge1 : q11EdgeS004G021082F01AtanP1 = N3.frac (952345692946425440961) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b25ebf73d40d78ad
  have hBridge2 : q11EdgeS004G021082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G021082F01AtanDown = N3.frac (-30860098719) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-30860098719 : Int) * (-30860098719 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (952345692946425440961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G021082F01AtanDown * q11EdgeS004G021082F01AtanDown) = N3.frac (952345692946425440961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082F01AtanDown ^ 2) = (q11EdgeS004G021082F01AtanDown * q11EdgeS004G021082F01AtanDown) := pow_two q11EdgeS004G021082F01AtanDown
  have hBridge10 : (q11EdgeS004G021082F01AtanDown ^ 2) = N3.frac (952345692946425440961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (952345692946425440961 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (952345692946425440961 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G021082F01AtanP0 * (q11EdgeS004G021082F01AtanDown ^ 2)) = N3.frac (952345692946425440961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (952345692946425440961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (952345692946425440961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G021082F01AtanP0 * (q11EdgeS004G021082F01AtanDown ^ 2)) = q11EdgeS004G021082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082F01AtanDown ^ 2) 0 q11EdgeS004G021082F01AtanP0 q11EdgeS004G021082F01AtanP1 q11EdgeS004G021082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_17308254f6a8f185 : q11EdgeS004G021082F01AtanP2 = N3.frac (906962318873607247892538495322223296603521) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G021082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082F01AtanP2_exact : (q11EdgeS004G021082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G021082F01AtanP2 := by
  have hBridge1 : q11EdgeS004G021082F01AtanP2 = N3.frac (906962318873607247892538495322223296603521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_17308254f6a8f185
  have hBridge2 : q11EdgeS004G021082F01AtanP1 = N3.frac (952345692946425440961) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b25ebf73d40d78ad
  have hBridge3 : q11EdgeS004G021082F01AtanDown = N3.frac (-30860098719) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-30860098719 : Int) * (-30860098719 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (952345692946425440961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G021082F01AtanDown * q11EdgeS004G021082F01AtanDown) = N3.frac (952345692946425440961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082F01AtanDown ^ 2) = (q11EdgeS004G021082F01AtanDown * q11EdgeS004G021082F01AtanDown) := pow_two q11EdgeS004G021082F01AtanDown
  have hBridge10 : (q11EdgeS004G021082F01AtanDown ^ 2) = N3.frac (952345692946425440961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (952345692946425440961 : Int) * (952345692946425440961 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (906962318873607247892538495322223296603521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G021082F01AtanP1 * (q11EdgeS004G021082F01AtanDown ^ 2)) = N3.frac (906962318873607247892538495322223296603521) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (906962318873607247892538495322223296603521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (906962318873607247892538495322223296603521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G021082F01AtanP1 * (q11EdgeS004G021082F01AtanDown ^ 2)) = q11EdgeS004G021082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082F01AtanDown ^ 2) 1 q11EdgeS004G021082F01AtanP1 q11EdgeS004G021082F01AtanP2 q11EdgeS004G021082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_106d036f4e4bbccb : q11EdgeS004G021082F01AtanP3 = N3.frac (863741658043982367605399947375702891759404075652426456010223681) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G021082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082F01AtanP3_exact : (q11EdgeS004G021082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G021082F01AtanP3 := by
  have hBridge1 : q11EdgeS004G021082F01AtanP3 = N3.frac (863741658043982367605399947375702891759404075652426456010223681) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_106d036f4e4bbccb
  have hBridge2 : q11EdgeS004G021082F01AtanP2 = N3.frac (906962318873607247892538495322223296603521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_17308254f6a8f185
  have hBridge3 : q11EdgeS004G021082F01AtanDown = N3.frac (-30860098719) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-30860098719 : Int) * (-30860098719 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (952345692946425440961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G021082F01AtanDown * q11EdgeS004G021082F01AtanDown) = N3.frac (952345692946425440961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082F01AtanDown ^ 2) = (q11EdgeS004G021082F01AtanDown * q11EdgeS004G021082F01AtanDown) := pow_two q11EdgeS004G021082F01AtanDown
  have hBridge10 : (q11EdgeS004G021082F01AtanDown ^ 2) = N3.frac (952345692946425440961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (906962318873607247892538495322223296603521 : Int) * (952345692946425440961 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (863741658043982367605399947375702891759404075652426456010223681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G021082F01AtanP2 * (q11EdgeS004G021082F01AtanDown ^ 2)) = N3.frac (863741658043982367605399947375702891759404075652426456010223681) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (863741658043982367605399947375702891759404075652426456010223681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (863741658043982367605399947375702891759404075652426456010223681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G021082F01AtanP2 * (q11EdgeS004G021082F01AtanDown ^ 2)) = q11EdgeS004G021082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082F01AtanDown ^ 2) 2 q11EdgeS004G021082F01AtanP2 q11EdgeS004G021082F01AtanP3 q11EdgeS004G021082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e4a383091de7a718 : q11EdgeS004G021082F01AtanP4 = N3.frac (822580647856590833903624280813726801278826576005547280146092342955830668014669597441) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G021082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082F01AtanP4_exact : (q11EdgeS004G021082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G021082F01AtanP4 := by
  have hBridge1 : q11EdgeS004G021082F01AtanP4 = N3.frac (822580647856590833903624280813726801278826576005547280146092342955830668014669597441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e4a383091de7a718
  have hBridge2 : q11EdgeS004G021082F01AtanP3 = N3.frac (863741658043982367605399947375702891759404075652426456010223681) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_106d036f4e4bbccb
  have hBridge3 : q11EdgeS004G021082F01AtanDown = N3.frac (-30860098719) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-30860098719 : Int) * (-30860098719 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (952345692946425440961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G021082F01AtanDown * q11EdgeS004G021082F01AtanDown) = N3.frac (952345692946425440961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082F01AtanDown ^ 2) = (q11EdgeS004G021082F01AtanDown * q11EdgeS004G021082F01AtanDown) := pow_two q11EdgeS004G021082F01AtanDown
  have hBridge10 : (q11EdgeS004G021082F01AtanDown ^ 2) = N3.frac (952345692946425440961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (863741658043982367605399947375702891759404075652426456010223681 : Int) * (952345692946425440961 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (822580647856590833903624280813726801278826576005547280146092342955830668014669597441 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G021082F01AtanP3 * (q11EdgeS004G021082F01AtanDown ^ 2)) = N3.frac (822580647856590833903624280813726801278826576005547280146092342955830668014669597441) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (822580647856590833903624280813726801278826576005547280146092342955830668014669597441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (822580647856590833903624280813726801278826576005547280146092342955830668014669597441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G021082F01AtanP3 * (q11EdgeS004G021082F01AtanDown ^ 2)) = q11EdgeS004G021082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082F01AtanDown ^ 2) 3 q11EdgeS004G021082F01AtanP3 q11EdgeS004G021082F01AtanP4 q11EdgeS004G021082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e6b1fba79a61e850 : q11EdgeS004G021082F01AtanP5 = N3.frac (783381137087304566848463166486939292608028460276090981258144040042571529148250466048141446346818782180801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G021082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082F01AtanP5_exact : (q11EdgeS004G021082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G021082F01AtanP5 := by
  have hBridge1 : q11EdgeS004G021082F01AtanP5 = N3.frac (783381137087304566848463166486939292608028460276090981258144040042571529148250466048141446346818782180801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e6b1fba79a61e850
  have hBridge2 : q11EdgeS004G021082F01AtanP4 = N3.frac (822580647856590833903624280813726801278826576005547280146092342955830668014669597441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e4a383091de7a718
  have hBridge3 : q11EdgeS004G021082F01AtanDown = N3.frac (-30860098719) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-30860098719 : Int) * (-30860098719 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (952345692946425440961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G021082F01AtanDown * q11EdgeS004G021082F01AtanDown) = N3.frac (952345692946425440961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082F01AtanDown ^ 2) = (q11EdgeS004G021082F01AtanDown * q11EdgeS004G021082F01AtanDown) := pow_two q11EdgeS004G021082F01AtanDown
  have hBridge10 : (q11EdgeS004G021082F01AtanDown ^ 2) = N3.frac (952345692946425440961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (822580647856590833903624280813726801278826576005547280146092342955830668014669597441 : Int) * (952345692946425440961 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (783381137087304566848463166486939292608028460276090981258144040042571529148250466048141446346818782180801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G021082F01AtanP4 * (q11EdgeS004G021082F01AtanDown ^ 2)) = N3.frac (783381137087304566848463166486939292608028460276090981258144040042571529148250466048141446346818782180801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (783381137087304566848463166486939292608028460276090981258144040042571529148250466048141446346818782180801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (783381137087304566848463166486939292608028460276090981258144040042571529148250466048141446346818782180801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G021082F01AtanP4 * (q11EdgeS004G021082F01AtanDown ^ 2)) = q11EdgeS004G021082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082F01AtanDown ^ 2) 4 q11EdgeS004G021082F01AtanP4 q11EdgeS004G021082F01AtanP5 q11EdgeS004G021082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_2f066633251515a8 : q11EdgeS004G021082F01AtanP6 = N3.frac (746049651840567770238441729258981263988351226011119119846883495192612652055933561364456783106328032527860485924313595653189761) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G021082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082F01AtanP6_exact : (q11EdgeS004G021082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G021082F01AtanP6 := by
  have hBridge1 : q11EdgeS004G021082F01AtanP6 = N3.frac (746049651840567770238441729258981263988351226011119119846883495192612652055933561364456783106328032527860485924313595653189761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2f066633251515a8
  have hBridge2 : q11EdgeS004G021082F01AtanP5 = N3.frac (783381137087304566848463166486939292608028460276090981258144040042571529148250466048141446346818782180801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e6b1fba79a61e850
  have hBridge3 : q11EdgeS004G021082F01AtanDown = N3.frac (-30860098719) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-30860098719 : Int) * (-30860098719 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (952345692946425440961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G021082F01AtanDown * q11EdgeS004G021082F01AtanDown) = N3.frac (952345692946425440961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082F01AtanDown ^ 2) = (q11EdgeS004G021082F01AtanDown * q11EdgeS004G021082F01AtanDown) := pow_two q11EdgeS004G021082F01AtanDown
  have hBridge10 : (q11EdgeS004G021082F01AtanDown ^ 2) = N3.frac (952345692946425440961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (783381137087304566848463166486939292608028460276090981258144040042571529148250466048141446346818782180801 : Int) * (952345692946425440961 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (746049651840567770238441729258981263988351226011119119846883495192612652055933561364456783106328032527860485924313595653189761 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G021082F01AtanP5 * (q11EdgeS004G021082F01AtanDown ^ 2)) = N3.frac (746049651840567770238441729258981263988351226011119119846883495192612652055933561364456783106328032527860485924313595653189761) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (746049651840567770238441729258981263988351226011119119846883495192612652055933561364456783106328032527860485924313595653189761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (746049651840567770238441729258981263988351226011119119846883495192612652055933561364456783106328032527860485924313595653189761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G021082F01AtanP5 * (q11EdgeS004G021082F01AtanDown ^ 2)) = q11EdgeS004G021082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082F01AtanDown ^ 2) 5 q11EdgeS004G021082F01AtanP5 q11EdgeS004G021082F01AtanP6 q11EdgeS004G021082F01AtanP5_exact hBridge19
def q11EdgeS004G021082F01AtanSeries : QI := ⟨((-482042477882995798893478554473835109029871120900716819014528903999557539070439499474371872356488573869334753657454907400377312065495144405473309097094930844319 : Rat) / (5005 * 2 ^ 520)), ((-482042477867371447381419175608862078787058946651525936266970746143931639682304236965454388389066070653174443230157723600911422278521034093586581539127936071009 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS004G021082F01AtanShifted : QI := ⟨((355385229877338129146133829441398990696899031153138877909051420706246362220317796211760782963132935978081124475809570422022794313357434301279613825709487171817448316194114961 : Rat) / (477313995361328125 * 2 ^ 520)), ((355385229878828183424165912109124242072697884812634542105065031692273425872561844532735240475066050197463765450694344043307971336814815741095375688264569166407438265572799087 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS004G021082F01AtanPositive : QI := ⟨((2218100656616782586572830602098142253141683538957579519882466337938017369036849450201554309269365877745500326326844888668939719269822083748582821198248202405090886149110091153 : Rat) / (477313995361328125 * 2 ^ 520)), ((2218100656618272640859054344762127599547190399833386250956902095644267202324775435171189341606801690038478350707775237443494990220308684266099149245309362595796830738781188719 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS004G021082F01AtanValue : QI := ⟨((1488603936589 : Rat) / 1099511627776), ((1488603936591 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_48b37f536cda97a6 : q11EdgeS004G021082F01AtanSeries.lo = N3.frac (-482042477882995798893478554473835109029871120900716819014528903999557539070439499474371872356488573869334753657454907400377312065495144405473309097094930844319) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G021082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4dff81da5b89ea7e : q11EdgeS004G021082F01AtanSeries.hi = N3.frac (-482042477867371447381419175608862078787058946651525936266970746143931639682304236965454388389066070653174443230157723600911422278521034093586581539127936071009) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G021082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082F01AtanSeries_exact : atser q11EdgeS004G021082F01AtanRatio = q11EdgeS004G021082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G021082F01AtanRatio q11EdgeS004G021082F01AtanDown q11EdgeS004G021082F01AtanUp q11EdgeS004G021082F01AtanH0 q11EdgeS004G021082F01AtanP6 q11EdgeS004G021082F01AtanSeries
    q11EdgeS004G021082F01AtanDown_exact q11EdgeS004G021082F01AtanUp_exact q11EdgeS004G021082F01AtanH0_exact q11EdgeS004G021082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G021082F01AtanDown = N3.frac (-30860098719) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G021082F01AtanUp = N3.frac (-15430049359) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G021082F01AtanH0 = N3.frac (993905270966867691637017319786453643437913269002239627510926978960614614015524420753443355055103996329200651152015198758557) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_61bd34e5b7d82f49
  have hBridge7 : q11EdgeS004G021082F01AtanP6 = N3.frac (746049651840567770238441729258981263988351226011119119846883495192612652055933561364456783106328032527860485924313595653189761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2f066633251515a8
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-30860098719 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30860098718 rfl
  have hBridge11 : q11EdgeS004G021082F01AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-30860098719 : Int) * (993905270966867691637017319786453643437913269002239627510926978960614614015524420753443355055103996329200651152015198758557 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (-30672014779371981542130005203322751435411230028769117537080994821925003001433164623006554296175077011530545716910270109477475265988483 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G021082F01AtanDown * q11EdgeS004G021082F01AtanH0) = N3.frac (-30672014779371981542130005203322751435411230028769117537080994821925003001433164623006554296175077011530545716910270109477475265988483) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G021082F01AtanDown) = N3.frac (30860098719) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-30860098719) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (30860098719 : Int) * (746049651840567770238441729258981263988351226011119119846883495192612652055933561364456783106328032527860485924313595653189761 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (23023165905075501438568021933661232524051918500747816630143216826135788361974508013412380664470454557406817713483627524171285311700016159 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G021082F01AtanDown) * q11EdgeS004G021082F01AtanP6) = N3.frac (23023165905075501438568021933661232524051918500747816630143216826135788361974508013412380664470454557406817713483627524171285311700016159) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (23023165905075501438568021933661232524051918500747816630143216826135788361974508013412380664470454557406817713483627524171285311700016159 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (23023165905075501438568021933661232524051918500747816630143216826135788361974508013412380664470454557406817713483627524171285311700016159 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G021082F01AtanDown) * q11EdgeS004G021082F01AtanP6) / (13 : Rat)) = N3.frac (23023165905075501438568021933661232524051918500747816630143216826135788361974508013412380664470454557406817713483627524171285311700016159) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-30672014779371981542130005203322751435411230028769117537080994821925003001433164623006554296175077011530545716910270109477475265988483 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (23023165905075501438568021933661232524051918500747816630143216826135788361974508013412380664470454557406817713483627524171285311700016159 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-482042477882995798893478554473835109029871120900716819014528903999557539070439499474371872356488573869334753657454907400377312065495144405473309097094930844319 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G021082F01AtanDown * q11EdgeS004G021082F01AtanH0) - (((-q11EdgeS004G021082F01AtanDown) * q11EdgeS004G021082F01AtanP6) / (13 : Rat))) = N3.frac (-482042477882995798893478554473835109029871120900716819014528903999557539070439499474371872356488573869334753657454907400377312065495144405473309097094930844319) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-30672014779371981542130005203322751435411230028769117537080994821925003001433164623006554296175077011530545716910270109477475265988483 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (23023165905075501438568021933661232524051918500747816630143216826135788361974508013412380664470454557406817713483627524171285311700016159 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-482042477882995798875750716726926972922173744011797669971008926753981720265229222518247315317768202699007220545812657391174062426112751211861419407085918401889 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G021082F01AtanDown * q11EdgeS004G021082F01AtanH0) + (((-q11EdgeS004G021082F01AtanDown) * q11EdgeS004G021082F01AtanP6) / (13 : Rat))) = N3.frac (-482042477882995798875750716726926972922173744011797669971008926753981720265229222518247315317768202699007220545812657391174062426112751211861419407085918401889) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-15430049359 : Int) * 1099511627776 - (-30860098719 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G021082F01AtanUp - q11EdgeS004G021082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-482042477882995798875750716726926972922173744011797669971008926753981720265229222518247315317768202699007220545812657391174062426112751211861419407085918401889 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-482042477867371447381419175608862078787058946651525936266970746143931639682304236965454388389066070653174443230157723600911422278521034093586581539127936071009 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G021082F01AtanDown * q11EdgeS004G021082F01AtanH0) + (((-q11EdgeS004G021082F01AtanDown) * q11EdgeS004G021082F01AtanP6) / (13 : Rat))) + (q11EdgeS004G021082F01AtanUp - q11EdgeS004G021082F01AtanDown)) = N3.frac (-482042477867371447381419175608862078787058946651525936266970746143931639682304236965454388389066070653174443230157723600911422278521034093586581539127936071009) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G021082F01AtanSeries.lo = N3.frac (-482042477882995798893478554473835109029871120900716819014528903999557539070439499474371872356488573869334753657454907400377312065495144405473309097094930844319) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_48b37f536cda97a6
  have hBridge53 : q11EdgeS004G021082F01AtanSeries.hi = N3.frac (-482042477867371447381419175608862078787058946651525936266970746143931639682304236965454388389066070653174443230157723600911422278521034093586581539127936071009) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4dff81da5b89ea7e
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-482042477882995798893478554473835109029871120900716819014528903999557539070439499474371872356488573869334753657454907400377312065495144405473309097094930844319 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-482042477882995798893478554473835109029871120900716819014528903999557539070439499474371872356488573869334753657454907400377312065495144405473309097094930844319 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G021082F01AtanDown * q11EdgeS004G021082F01AtanH0) - (((-q11EdgeS004G021082F01AtanDown) * q11EdgeS004G021082F01AtanP6) / (13 : Rat))) = q11EdgeS004G021082F01AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-482042477867371447381419175608862078787058946651525936266970746143931639682304236965454388389066070653174443230157723600911422278521034093586581539127936071009 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-482042477867371447381419175608862078787058946651525936266970746143931639682304236965454388389066070653174443230157723600911422278521034093586581539127936071009 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G021082F01AtanDown * q11EdgeS004G021082F01AtanH0) + (((-q11EdgeS004G021082F01AtanDown) * q11EdgeS004G021082F01AtanP6) / (13 : Rat))) + (q11EdgeS004G021082F01AtanUp - q11EdgeS004G021082F01AtanDown)) = q11EdgeS004G021082F01AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_78a4b38a9e0e28ff : q11EdgeS004G021082F01AtanShifted.lo = N3.frac (355385229877338129146133829441398990696899031153138877909051420706246362220317796211760782963132935978081124475809570422022794313357434301279613825709487171817448316194114961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G021082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_af53f000716b33e3 : q11EdgeS004G021082F01AtanShifted.hi = N3.frac (355385229878828183424165912109124242072697884812634542105065031692273425872561844532735240475066050197463765450694344043307971336814815741095375688264569166407438265572799087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G021082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082F01AtanShifted_exact : atanS q11EdgeS004G021082F01AtanReduced = q11EdgeS004G021082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G021082F01AtanReduced q11EdgeS004G021082F01AtanRatio q11EdgeS004G021082F01AtanIndex q11EdgeS004G021082F01AtanSeries q11EdgeS004G021082F01AtanShifted
    q11EdgeS004G021082F01AtanIndex_exact q11EdgeS004G021082F01AtanRatio_exact q11EdgeS004G021082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G021082F01AtanSeries.lo = N3.frac (-482042477882995798893478554473835109029871120900716819014528903999557539070439499474371872356488573869334753657454907400377312065495144405473309097094930844319) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_48b37f536cda97a6
  have hBridge9 : q11EdgeS004G021082F01AtanSeries.hi = N3.frac (-482042477867371447381419175608862078787058946651525936266970746143931639682304236965454388389066070653174443230157723600911422278521034093586581539127936071009) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4dff81da5b89ea7e
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-482042477882995798893478554473835109029871120900716819014528903999557539070439499474371872356488573869334753657454907400377312065495144405473309097094930844319 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (355385229877338129146133829441398990696899031153138877909051420706246362220317796211760782963132935978081124475809570422022794313357434301279613825709487171817448316194114961 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G021082F01AtanSeries.lo) = N3.frac (355385229877338129146133829441398990696899031153138877909051420706246362220317796211760782963132935978081124475809570422022794313357434301279613825709487171817448316194114961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-482042477867371447381419175608862078787058946651525936266970746143931639682304236965454388389066070653174443230157723600911422278521034093586581539127936071009 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (355385229878828183424165912109124242072697884812634542105065031692273425872561844532735240475066050197463765450694344043307971336814815741095375688264569166407438265572799087 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G021082F01AtanSeries.hi) = N3.frac (355385229878828183424165912109124242072697884812634542105065031692273425872561844532735240475066050197463765450694344043307971336814815741095375688264569166407438265572799087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G021082F01AtanShifted.lo = N3.frac (355385229877338129146133829441398990696899031153138877909051420706246362220317796211760782963132935978081124475809570422022794313357434301279613825709487171817448316194114961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_78a4b38a9e0e28ff
  have hBridge21 : q11EdgeS004G021082F01AtanShifted.hi = N3.frac (355385229878828183424165912109124242072697884812634542105065031692273425872561844532735240475066050197463765450694344043307971336814815741095375688264569166407438265572799087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_af53f000716b33e3
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (355385229877338129146133829441398990696899031153138877909051420706246362220317796211760782963132935978081124475809570422022794313357434301279613825709487171817448316194114961 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (355385229877338129146133829441398990696899031153138877909051420706246362220317796211760782963132935978081124475809570422022794313357434301279613825709487171817448316194114961 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G021082F01AtanSeries.lo) = q11EdgeS004G021082F01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (355385229878828183424165912109124242072697884812634542105065031692273425872561844532735240475066050197463765450694344043307971336814815741095375688264569166407438265572799087 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (355385229878828183424165912109124242072697884812634542105065031692273425872561844532735240475066050197463765450694344043307971336814815741095375688264569166407438265572799087 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G021082F01AtanSeries.hi) = q11EdgeS004G021082F01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G021082F01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_5d78128e9a84edcf : q11EdgeS004G021082F01AtanPositive.lo = N3.frac (2218100656616782586572830602098142253141683538957579519882466337938017369036849450201554309269365877745500326326844888668939719269822083748582821198248202405090886149110091153) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G021082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bdad87cf0343094f : q11EdgeS004G021082F01AtanPositive.hi = N3.frac (2218100656618272640859054344762127599547190399833386250956902095644267202324775435171189341606801690038478350707775237443494990220308684266099149245309362595796830738781188719) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G021082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082F01AtanPositive_exact : atanP q11EdgeS004G021082F01AtanMagnitude = q11EdgeS004G021082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G021082F01AtanMagnitude q11EdgeS004G021082F01AtanReduced q11EdgeS004G021082F01AtanShifted q11EdgeS004G021082F01AtanPositive
    q11EdgeS004G021082F01AtanReduced_exact q11EdgeS004G021082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G021082F01AtanMagnitude = N3.frac (5148060975422639959789) (1134563147525000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1134563147525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1134563147524999999999 rfl
  have hInt7 : (1 : Int) * 1134563147525000000000 < (5148060975422639959789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4013497827897639959788 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G021082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G021082F01AtanShifted.lo = N3.frac (355385229877338129146133829441398990696899031153138877909051420706246362220317796211760782963132935978081124475809570422022794313357434301279613825709487171817448316194114961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_78a4b38a9e0e28ff
  have hBridge24 : q11EdgeS004G021082F01AtanShifted.hi = N3.frac (355385229878828183424165912109124242072697884812634542105065031692273425872561844532735240475066050197463765450694344043307971336814815741095375688264569166407438265572799087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_af53f000716b33e3
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (355385229878828183424165912109124242072697884812634542105065031692273425872561844532735240475066050197463765450694344043307971336814815741095375688264569166407438265572799087 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2218100656616782586572830602098142253141683538957579519882466337938017369036849450201554309269365877745500326326844888668939719269822083748582821198248202405090886149110091153 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G021082F01AtanShifted.hi) = N3.frac (2218100656616782586572830602098142253141683538957579519882466337938017369036849450201554309269365877745500326326844888668939719269822083748582821198248202405090886149110091153) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (355385229877338129146133829441398990696899031153138877909051420706246362220317796211760782963132935978081124475809570422022794313357434301279613825709487171817448316194114961 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2218100656618272640859054344762127599547190399833386250956902095644267202324775435171189341606801690038478350707775237443494990220308684266099149245309362595796830738781188719 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G021082F01AtanShifted.lo) = N3.frac (2218100656618272640859054344762127599547190399833386250956902095644267202324775435171189341606801690038478350707775237443494990220308684266099149245309362595796830738781188719) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G021082F01AtanPositive.lo = N3.frac (2218100656616782586572830602098142253141683538957579519882466337938017369036849450201554309269365877745500326326844888668939719269822083748582821198248202405090886149110091153) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5d78128e9a84edcf
  have hBridge46 : q11EdgeS004G021082F01AtanPositive.hi = N3.frac (2218100656618272640859054344762127599547190399833386250956902095644267202324775435171189341606801690038478350707775237443494990220308684266099149245309362595796830738781188719) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bdad87cf0343094f
  have hInt47 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (2218100656616782586572830602098142253141683538957579519882466337938017369036849450201554309269365877745500326326844888668939719269822083748582821198248202405090886149110091153 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2218100656616782586572830602098142253141683538957579519882466337938017369036849450201554309269365877745500326326844888668939719269822083748582821198248202405090886149110091153 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G021082F01AtanShifted.hi) = q11EdgeS004G021082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (2218100656618272640859054344762127599547190399833386250956902095644267202324775435171189341606801690038478350707775237443494990220308684266099149245309362595796830738781188719 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2218100656618272640859054344762127599547190399833386250956902095644267202324775435171189341606801690038478350707775237443494990220308684266099149245309362595796830738781188719 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G021082F01AtanShifted.lo) = q11EdgeS004G021082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G021082F01AtanValue_exact : atanI q11EdgeS004G021082F01AtanArgument = q11EdgeS004G021082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G021082F01AtanArgument q11EdgeS004G021082F01AtanMagnitude q11EdgeS004G021082F01AtanPositive q11EdgeS004G021082F01AtanValue
    q11EdgeS004G021082F01AtanMagnitude_exact q11EdgeS004G021082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G021082F01AtanArgument = N3.frac (5148060975422639959789) (1134563147525000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1134563147525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1134563147524999999999 rfl
  have hInt7 : (0 : Int) * 1134563147525000000000 ≤ (5148060975422639959789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5148060975422639959789 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G021082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G021082F01AtanPositive.lo = N3.frac (2218100656616782586572830602098142253141683538957579519882466337938017369036849450201554309269365877745500326326844888668939719269822083748582821198248202405090886149110091153) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5d78128e9a84edcf
  have hBridge10 : q11EdgeS004G021082F01AtanPositive.hi = N3.frac (2218100656618272640859054344762127599547190399833386250956902095644267202324775435171189341606801690038478350707775237443494990220308684266099149245309362595796830738781188719) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bdad87cf0343094f
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1488603936589 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (2218100656616782586572830602098142253141683538957579519882466337938017369036849450201554309269365877745500326326844888668939719269822083748582821198248202405090886149110091153 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1450951051670127405819788460284824139562549177205468484666880958485619678802714866785762550764305630872884728338871016405813189102484179026615654981127147030328577462766665728 rfl
  have hInt13 : (2218100656616782586572830602098142253141683538957579519882466337938017369036849450201554309269365877745500326326844888668939719269822083748582821198248202405090886149110091153 : Int) * 1099511627776 < ((1488603936589 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 187380947581891600121812982977389236121880166839085442469506371246495286297824747933314130444809399781134057066972799134300047798731460196575273077355540969671422537233334271 rfl
  have hBridge14 : (rdn q11EdgeS004G021082F01AtanPositive.lo) = N3.frac (1488603936589) 1099511627776 := root129_rdn_cert (1488603936589 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1488603936591 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (2218100656618272640859054344762127599547190399833386250956902095644267202324775435171189341606801690038478350707775237443494990220308684266099149245309362595796830738781188719 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1450951066138581508495653854752689935772347693991255933869183875689634534673699590035133945724249201892208417323700014115948786492290391486044101232828181379257458715938258943 rfl
  have hInt17 : (2218100656618272640859054344762127599547190399833386250956902095644267202324775435171189341606801690038478350707775237443494990220308684266099149245309362595796830738781188719 : Int) * 1099511627776 ≤ (1488603936591 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 187380933113437497445947588509523439912081650053297993267203454042480430426840024683942735484865828761810368082143801424164450408925247737146826825654506620742541284061741056 rfl
  have hBridge18 : (rup q11EdgeS004G021082F01AtanPositive.hi) = N3.frac (1488603936591) 1099511627776 := root129_rup_cert (1488603936591 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G021082F01AtanValue.lo = N3.frac (1488603936589) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G021082F01AtanValue.hi = N3.frac (1488603936591) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1488603936589 : Int) * 1099511627776 = (1488603936589 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G021082F01AtanPositive.lo) = q11EdgeS004G021082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1488603936591 : Int) * 1099511627776 = (1488603936591 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G021082F01AtanPositive.hi) = q11EdgeS004G021082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G021082F01 : EV := ⟨⟨((2315425952415 : Rat) / 1099511627776), ((2315425952423 : Rat) / 1099511627776)⟩, ⟨((710986300527 : Rat) / 549755813888), ((2843945202111 : Rat) / 2199023255552)⟩, ⟨((1488603936589 : Rat) / 1099511627776), ((1488603936591 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G021082F01AtU_exact : edge q11EdgeS004G021082F01U q11EdgeS004G021082Y = q11EdgeS004G021082F01 := by
  refine q11Edge082_exact q11EdgeS004G021082F01U q11EdgeS004G021082Y q11EdgeS004G021082F01LogArgument q11EdgeS004G021082F01AtanArgument q11EdgeS004G021082F01LogValue q11EdgeS004G021082F01AtanValue q11EdgeS004G021082F01
    q11EdgeS004G021082F01LogArgument_exact q11EdgeS004G021082F01AtanArgument_exact q11EdgeS004G021082F01LogValue_exact q11EdgeS004G021082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G021082F01U = N3.frac (5148060975422639959789) (1446370555210134805000) := rfl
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
  have hInt18 : (0 : Int) * 1446370555210134805000 ≤ (5148060975422639959789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5148060975422639959789 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G021082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (289274111042026961 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 289274111042026960 rfl
  have hInt22 : (0 : Int) * 289274111042026961 ≤ (226912629505000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 226912629505000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G021082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G021082F01LogValue.lo = N3.frac (710986300527) (274877906944) := rfl
  have hBridge25 : q11EdgeS004G021082F01LogValue.hi = N3.frac (2843945202111) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (710986300527 : Int) * (549755813888 : Int) = (710986300527 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082F01LogValue.lo) = N3.frac (710986300527) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2843945202111 : Int) * (2199023255552 : Int) = (2843945202111 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082F01LogValue.hi) = N3.frac (2843945202111) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G021082F01AtanValue.lo = N3.frac (1488603936589) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G021082F01AtanValue.hi = N3.frac (1488603936591) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((710986300527 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (161230486639 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082F01LogValue.lo) - (1 : Rat)) = N3.frac (161230486639) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1446370555210134805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (795150621763186098588971171840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5148060975422639959789 : Int) * (161230486639 : Int) * (795150621763186098588971171840000 : Int) = (830024376314637259414867861759171 : Int) * 1446370555210134805000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS004G021082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082F01LogValue.lo) - (1 : Rat))) = N3.frac (830024376314637259414867861759171) (795150621763186098588971171840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (289274111042026961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4969691386019913116181069824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (226912629505000000 : Int) * (1488603936589 : Int) * (4969691386019913116181069824 : Int) = (5277859899107879225913203125 : Int) * 289274111042026961 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G021082Y * q11EdgeS004G021082F01AtanValue.lo) = N3.frac (5277859899107879225913203125) (4969691386019913116181069824) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (795150621763186098588971171840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4969691386019913116181069824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (795150621763186098588971171840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((830024376314637259414867861759171 : Int) * 4969691386019913116181069824 + (5277859899107879225913203125 : Int) * 795150621763186098588971171840000) * (795150621763186098588971171840000 : Int) = (1674481960171897935560980361759171 : Int) * 795150621763186098588971171840000 * 4969691386019913116181069824 := rfl
  have hBridge57 : ((q11EdgeS004G021082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G021082Y * q11EdgeS004G021082F01AtanValue.lo)) = N3.frac (1674481960171897935560980361759171) (795150621763186098588971171840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2843945202111 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (644921946559 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082F01LogValue.hi) - (1 : Rat)) = N3.frac (644921946559) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1446370555210134805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (3180602487052744394355884687360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5148060975422639959789 : Int) * (644921946559 : Int) * (3180602487052744394355884687360000 : Int) = (3320097505273993220585739366916051 : Int) * 1446370555210134805000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G021082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082F01LogValue.hi) - (1 : Rat))) = N3.frac (3320097505273993220585739366916051) (3180602487052744394355884687360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (289274111042026961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4969691386019913116181069824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (226912629505000000 : Int) * (1488603936591 : Int) * (4969691386019913116181069824 : Int) = (5277859899114970245585234375 : Int) * 289274111042026961 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G021082Y * q11EdgeS004G021082F01AtanValue.hi) = N3.frac (5277859899114970245585234375) (4969691386019913116181069824) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (3180602487052744394355884687360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4969691386019913116181069824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (3180602487052744394355884687360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((3320097505273993220585739366916051 : Int) * 4969691386019913116181069824 + (5277859899114970245585234375 : Int) * 3180602487052744394355884687360000) * (3180602487052744394355884687360000 : Int) = (6697927840707574177760289366916051 : Int) * 3180602487052744394355884687360000 * 4969691386019913116181069824 := rfl
  have hBridge77 : ((q11EdgeS004G021082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G021082Y * q11EdgeS004G021082F01AtanValue.hi)) = N3.frac (6697927840707574177760289366916051) (3180602487052744394355884687360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (795150621763186098588971171840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (2315425952415 : Int) * 795150621763186098588971171840000 ≤ (1674481960171897935560980361759171 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 746100989730810095584821112733696 rfl
  have hInt80 : (1674481960171897935560980361759171 : Int) * 1099511627776 < ((2315425952415 : Int)+1) * 795150621763186098588971171840000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49049632032376003004150059106303 rfl
  have hBridge81 : (rdn ((q11EdgeS004G021082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G021082Y * q11EdgeS004G021082F01AtanValue.lo))) = N3.frac (2315425952415) 1099511627776 := root129_rdn_cert (2315425952415 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (3180602487052744394355884687360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((2315425952423 : Int)-1) * 3180602487052744394355884687360000 < (6697927840707574177760289366916051 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2691106751084676299718051365912575 rfl
  have hInt84 : (6697927840707574177760289366916051 : Int) * 1099511627776 ≤ (2315425952423 : Int) * 3180602487052744394355884687360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 489495735968068094637833321447424 rfl
  have hBridge85 : (rup ((q11EdgeS004G021082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G021082Y * q11EdgeS004G021082F01AtanValue.hi))) = N3.frac (2315425952423) 1099511627776 := root129_rup_cert (2315425952423 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G021082F01.g.lo = N3.frac (2315425952415) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (2315425952415 : Int) * 1099511627776 = (2315425952415 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G021082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G021082Y * q11EdgeS004G021082F01AtanValue.lo))) = q11EdgeS004G021082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G021082F01.g.hi = N3.frac (2315425952423) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2315425952423 : Int) * 1099511627776 = (2315425952423 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G021082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G021082Y * q11EdgeS004G021082F01AtanValue.hi))) = q11EdgeS004G021082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G021082F01.l.lo = N3.frac (710986300527) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (710986300527 : Int) * 549755813888 = (710986300527 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082F01LogValue.lo) = q11EdgeS004G021082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G021082F01.l.hi = N3.frac (2843945202111) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2843945202111 : Int) * 2199023255552 = (2843945202111 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082F01LogValue.hi) = q11EdgeS004G021082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G021082F01.a.lo = N3.frac (1488603936589) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1488603936589 : Int) * 1099511627776 = (1488603936589 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G021082F01AtanValue.lo = q11EdgeS004G021082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G021082F01.a.hi = N3.frac (1488603936591) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1488603936591 : Int) * 1099511627776 = (1488603936591 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G021082F01AtanValue.hi = q11EdgeS004G021082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G021082F01_exact : edge (q11EdgeS004G021082X + frequencyEdge 1) q11EdgeS004G021082Y = q11EdgeS004G021082F01 := by
  rw [q11EdgeS004G021082F01U_exact]
  exact q11EdgeS004G021082F01AtU_exact

end Li2Lean.P0.Q11Data
end
