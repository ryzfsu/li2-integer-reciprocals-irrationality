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
def q11EdgeS004G021082F02U : Rat := ((6594431530632774764789 : Rat) / 1446370555210134805000)
def q11EdgeS004G021082F02LogArgument : Rat := ((44773760747925555534651859697293774274214521 : Rat) / 2091987782978873614109490186272388025000000)
def q11EdgeS004G021082F02AtanArgument : Rat := ((6594431530632774764789 : Rat) / 1134563147525000000000)
theorem q11EdgeS004G021082F02U_exact : q11EdgeS004G021082X + frequencyEdge 2 = q11EdgeS004G021082F02U := by
  have hBridge1 : q11EdgeS004G021082X = N3.frac (2978505142607437752289) (1446370555210134805000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1446370555210134805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1446370555210134805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((2978505142607437752289 : Int) * 2 + (5 : Int) * 1446370555210134805000) * (1446370555210134805000 : Int) = (6594431530632774764789 : Int) * 1446370555210134805000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G021082X + frequencyEdge 2) = N3.frac (6594431530632774764789) (1446370555210134805000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G021082F02U = N3.frac (6594431530632774764789) (1446370555210134805000) := rfl
  have hInt9 : (1446370555210134805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1446370555210134805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (6594431530632774764789 : Int) * 1446370555210134805000 = (6594431530632774764789 : Int) * 1446370555210134805000 := rfl
  have hBridge12 : (q11EdgeS004G021082X + frequencyEdge 2) = q11EdgeS004G021082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G021082F02LogArgument_exact : q11EdgeS004G021082F02U ^ 2 + q11EdgeS004G021082Y ^ 2 = q11EdgeS004G021082F02LogArgument := by
  have hBridge1 : q11EdgeS004G021082F02U = N3.frac (6594431530632774764789) (1446370555210134805000) := rfl
  have hInt2 : (1446370555210134805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1446370555210134805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2091987782978873614109490186272388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6594431530632774764789 : Int) * (6594431530632774764789 : Int) * (2091987782978873614109490186272388025000000 : Int) = (43486527212203720621026234697293774274214521 : Int) * 1446370555210134805000 * 1446370555210134805000 := rfl
  have hBridge6 : (q11EdgeS004G021082F02U * q11EdgeS004G021082F02U) = N3.frac (43486527212203720621026234697293774274214521) (2091987782978873614109490186272388025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082F02U ^ 2) = (q11EdgeS004G021082F02U * q11EdgeS004G021082F02U) := pow_two q11EdgeS004G021082F02U
  have hBridge8 : (q11EdgeS004G021082F02U ^ 2) = N3.frac (43486527212203720621026234697293774274214521) (2091987782978873614109490186272388025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((43486527212203720621026234697293774274214521 : Int) * 83679511319154944564379607450895521 + (51489341428873396545025000000000000 : Int) * 2091987782978873614109490186272388025000000) * (2091987782978873614109490186272388025000000 : Int) = (44773760747925555534651859697293774274214521 : Int) * 2091987782978873614109490186272388025000000 * 83679511319154944564379607450895521 := rfl
  have hBridge21 : ((q11EdgeS004G021082F02U ^ 2) + (q11EdgeS004G021082Y ^ 2)) = N3.frac (44773760747925555534651859697293774274214521) (2091987782978873614109490186272388025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G021082F02LogArgument = N3.frac (44773760747925555534651859697293774274214521) (2091987782978873614109490186272388025000000) := rfl
  have hInt23 : (2091987782978873614109490186272388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2091987782978873614109490186272388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (44773760747925555534651859697293774274214521 : Int) * 2091987782978873614109490186272388025000000 = (44773760747925555534651859697293774274214521 : Int) * 2091987782978873614109490186272388025000000 := rfl
  have hBridge26 : ((q11EdgeS004G021082F02U ^ 2) + (q11EdgeS004G021082Y ^ 2)) = q11EdgeS004G021082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G021082F02AtanArgument_exact : q11EdgeS004G021082F02U / q11EdgeS004G021082Y = q11EdgeS004G021082F02AtanArgument := by
  have hBridge1 : q11EdgeS004G021082F02U = N3.frac (6594431530632774764789) (1446370555210134805000) := rfl
  have hBridge2 : q11EdgeS004G021082Y = N3.frac (226912629505000000) (289274111042026961) := rfl
  have hInt3 : (1446370555210134805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (289274111042026961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1134563147525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (226912629505000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6594431530632774764789 : Int) * 289274111042026961 * (1134563147525000000000 : Int) = (6594431530632774764789 : Int) * 1446370555210134805000 * (226912629505000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G021082F02U / q11EdgeS004G021082Y) = N3.frac (6594431530632774764789) (1134563147525000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G021082F02AtanArgument = N3.frac (6594431530632774764789) (1134563147525000000000) := rfl
  have hInt10 : (1134563147525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1134563147525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6594431530632774764789 : Int) * 1134563147525000000000 = (6594431530632774764789 : Int) * 1134563147525000000000 := rfl
  have hBridge13 : (q11EdgeS004G021082F02U / q11EdgeS004G021082Y) = q11EdgeS004G021082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G021082F02LogK : Int := 5
def q11EdgeS004G021082F02LogDown : Rat := ((735384172683 : Rat) / 1099511627776)
def q11EdgeS004G021082F02LogUp : Rat := ((183846043171 : Rat) / 274877906944)
def q11EdgeS004G021082F02LogY : Rat := ((-364127455093 : Rat) / 1834895800459)
theorem q11EdgeS004G021082F02LogK_exact : logRed q11EdgeS004G021082F02LogArgument = q11EdgeS004G021082F02LogK := by
  have hBridge1 : q11EdgeS004G021082F02LogArgument = N3.frac (44773760747925555534651859697293774274214521) (2091987782978873614109490186272388025000000) := rfl
  have hInt2 : (2091987782978873614109490186272388025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-764611802890483176701724698942765747832119 : Int) * 44773760747925555534651859697293774274214521 + (16364601268803983433322970434569166286780852 : Int) * 2091987782978873614109490186272388025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G021082F02LogArgument.num = (44773760747925555534651859697293774274214521 : Int) ∧ q11EdgeS004G021082F02LogArgument.den = (2091987782978873614109490186272388025000000 : Nat) := N3.canonical hInt2 (-764611802890483176701724698942765747832119) (16364601268803983433322970434569166286780852) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 44773760747925555534651859697293774274214521 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (44773760747925555534651859697293774274214521 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 44773760747925555534651859697293774274214521 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 2091987782978873614109490186272388025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (2091987782978873614109490186272388025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 2091987782978873614109490186272388025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (2091987782978873614109490186272388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (66943609055323955651503685960716416800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (44773760747925555534651859697293774274214521 : Int) * 1 * (66943609055323955651503685960716416800000000 : Int) = (44773760747925555534651859697293774274214521 : Int) * 2091987782978873614109490186272388025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS004G021082F02LogArgument / pow2z (5 : Int)) = N3.frac (44773760747925555534651859697293774274214521) (66943609055323955651503685960716416800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (66943609055323955651503685960716416800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 66943609055323955651503685960716416799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (44773760747925555534651859697293774274214521 : Int) * 3 ≤ (4 : Int) * 66943609055323955651503685960716416800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 133453153977519156002059164750984344377356437 rfl
  have hBridge42 : (q11EdgeS004G021082F02LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (66943609055323955651503685960716416800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 66943609055323955651503685960716416799999999 rfl
  have hInt45 : (2 : Int) * 66943609055323955651503685960716416800000000 ≤ (44773760747925555534651859697293774274214521 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 434064133128755300948207170448489222643563 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G021082F02LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 140 = 5 := rfl
  have he : (Nat.log2 q11EdgeS004G021082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G021082F02LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 44773760747925555534651859697293774274214521 : Int) - (Nat.log2 2091987782978873614109490186272388025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G021082F02LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS004G021082F02LogDown_exact : rdn (q11EdgeS004G021082F02LogArgument / pow2z q11EdgeS004G021082F02LogK) = q11EdgeS004G021082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G021082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G021082F02LogK]
  have hBridge8 : pow2z q11EdgeS004G021082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082F02LogArgument = N3.frac (44773760747925555534651859697293774274214521) (2091987782978873614109490186272388025000000) := rfl
  have hInt10 : (2091987782978873614109490186272388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (66943609055323955651503685960716416800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (44773760747925555534651859697293774274214521 : Int) * 1 * (66943609055323955651503685960716416800000000 : Int) = (44773760747925555534651859697293774274214521 : Int) * 2091987782978873614109490186272388025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G021082F02LogArgument / pow2z q11EdgeS004G021082F02LogK) = N3.frac (44773760747925555534651859697293774274214521) (66943609055323955651503685960716416800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (66943609055323955651503685960716416800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (735384172683 : Int) * 66943609055323955651503685960716416800000000 ≤ (44773760747925555534651859697293774274214521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41208477842131864090564167868118694126135296 rfl
  have hInt18 : (44773760747925555534651859697293774274214521 : Int) * 1099511627776 < ((735384172683 : Int)+1) * 66943609055323955651503685960716416800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25735131213192091560939518092597722673864703 rfl
  have hBridge19 : (rdn (q11EdgeS004G021082F02LogArgument / pow2z q11EdgeS004G021082F02LogK)) = N3.frac (735384172683) 1099511627776 := root129_rdn_cert (735384172683 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G021082F02LogDown = N3.frac (735384172683) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (735384172683 : Int) * 1099511627776 = (735384172683 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G021082F02LogArgument / pow2z q11EdgeS004G021082F02LogK)) = q11EdgeS004G021082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G021082F02LogUp_exact : rup (q11EdgeS004G021082F02LogArgument / pow2z q11EdgeS004G021082F02LogK) = q11EdgeS004G021082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G021082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G021082F02LogK]
  have hBridge8 : pow2z q11EdgeS004G021082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082F02LogArgument = N3.frac (44773760747925555534651859697293774274214521) (2091987782978873614109490186272388025000000) := rfl
  have hInt10 : (2091987782978873614109490186272388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (66943609055323955651503685960716416800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (44773760747925555534651859697293774274214521 : Int) * 1 * (66943609055323955651503685960716416800000000 : Int) = (44773760747925555534651859697293774274214521 : Int) * 2091987782978873614109490186272388025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G021082F02LogArgument / pow2z q11EdgeS004G021082F02LogK) = N3.frac (44773760747925555534651859697293774274214521) (66943609055323955651503685960716416800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (66943609055323955651503685960716416800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((735384172684 : Int)-1) * 66943609055323955651503685960716416800000000 < (44773760747925555534651859697293774274214521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41208477842131864090564167868118694126135295 rfl
  have hInt18 : (44773760747925555534651859697293774274214521 : Int) * 1099511627776 ≤ (735384172684 : Int) * 66943609055323955651503685960716416800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25735131213192091560939518092597722673864704 rfl
  have hBridge19 : (rup (q11EdgeS004G021082F02LogArgument / pow2z q11EdgeS004G021082F02LogK)) = N3.frac (735384172684) 1099511627776 := root129_rup_cert (735384172684 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G021082F02LogUp = N3.frac (183846043171) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (735384172684 : Int) * 274877906944 = (183846043171 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G021082F02LogArgument / pow2z q11EdgeS004G021082F02LogK)) = q11EdgeS004G021082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G021082F02LogY_exact : logCoordinate q11EdgeS004G021082F02LogDown = q11EdgeS004G021082F02LogY := by
  have hBridge1 : q11EdgeS004G021082F02LogDown = N3.frac (735384172683) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((735384172683 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-364127455093 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G021082F02LogDown - (1 : Rat)) = N3.frac (-364127455093) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((735384172683 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1834895800459 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G021082F02LogDown + (1 : Rat)) = N3.frac (1834895800459) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1834895800459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1834895800459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-364127455093 : Int) * 1099511627776 * (1834895800459 : Int) = (-364127455093 : Int) * 1099511627776 * (1834895800459 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G021082F02LogDown - (1 : Rat)) / (q11EdgeS004G021082F02LogDown + (1 : Rat))) = N3.frac (-364127455093) (1834895800459) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G021082F02LogDown = ((q11EdgeS004G021082F02LogDown - (1 : Rat)) / (q11EdgeS004G021082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G021082F02LogDown = N3.frac (-364127455093) (1834895800459) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G021082F02LogY = N3.frac (-364127455093) (1834895800459) := rfl
  have hInt23 : (1834895800459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1834895800459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-364127455093 : Int) * 1834895800459 = (-364127455093 : Int) * 1834895800459 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G021082F02LogDown = q11EdgeS004G021082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G021082F02LogH0 : Rat := ((1519210510654286866093631431867182364865996974052531682952583238468925148405334777831491004303454293504649679355650563500228748 : Rat) / 1499054097744858664014670699210393062539738587830375053073364593949475209012241188590902832890334304244145370709585631614994465)
def q11EdgeS004G021082F02LogH1 : Rat := ((152021983526281151113474084786729854995567797253597671458673219334640312336886785502482104601065035267 : Rat) / 445240326469074009811997086192754827835254021098573815328604878490118954753352710761261773424927244265)
def q11EdgeS004G021082F02LogH2 : Rat := ((27216033882485237809240231536476683500523234617619816206410774313775380270688 : Rat) / 132242691316153010009896770265461327717236989899936322317011467460133813550065)
def q11EdgeS004G021082F02LogH3 : Rat := ((1157708039730081820296697648596233970364050224807615 : Rat) / 7855590954766780482455021412386657711527455283646373)
def q11EdgeS004G021082F02LogH4 : Rat := ((38228567815935360375465332 : Rat) / 333317417255665360116457419)
def q11EdgeS004G021082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G021082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G021082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G021082F02LogP1 : Rat := ((132588803552504731638649 : Rat) / 3366842598542074344610681)
def q11EdgeS004G021082F02LogP2 : Rat := ((17579790827484691344870877377389549304710545201 : Rat) / 11335629083357547593730189628263575341309459283761)
def q11EdgeS004G021082F02LogP3 : Rat := ((2330883432519492339643902451326042584860092836680779486045930913073449 : Rat) / 38165278879120637809494017392629531808726404011525634146323655832650451241)
def q11EdgeS004G021082F02LogP4 : Rat := ((309049045538114888846209612936741971935000039963975081305439615646574104747525054690664130401 : Rat) / 128496486715461474693217052292281335594589905078953482057317425249673580015397607723307871118305121)
def q11EdgeS004G021082F02LogP5 : Rat := ((40976443186942203956813764459317410990692915416569689351717058537677096979462486122110751005432302234691383347468249 : Rat) / 432627445236611447046081009873129310978279534727380967697940719754538299859232666260000817572968053172913526900313313597401)
def q11EdgeS004G021082F02LogP6 : Rat := ((5433017575993850799323650298188813884822698256871059424858639682092350039277132167862550037566086386696218296212144229710188728263268755601 : Rat) / 1456588511921051847926396248824644556055442481937821916813385793598157794335137270956778139522092755205348210971335686109164007271585661840918440081)
theorem q11EdgeS004G021082F02LogH6_exact : hsum (q11EdgeS004G021082F02LogY ^ 2) 6 0 = q11EdgeS004G021082F02LogH6 := by
  have hBridge1 : q11EdgeS004G021082F02LogY = N3.frac (-364127455093) (1834895800459) := rfl
  have hInt2 : (1834895800459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834895800459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3366842598542074344610681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364127455093 : Int) * (-364127455093 : Int) * (3366842598542074344610681 : Int) = (132588803552504731638649 : Int) * 1834895800459 * 1834895800459 := rfl
  have hBridge6 : (q11EdgeS004G021082F02LogY * q11EdgeS004G021082F02LogY) = N3.frac (132588803552504731638649) (3366842598542074344610681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082F02LogY ^ 2) = (q11EdgeS004G021082F02LogY * q11EdgeS004G021082F02LogY) := pow_two q11EdgeS004G021082F02LogY
  have hBridge8 : (q11EdgeS004G021082F02LogY ^ 2) = N3.frac (132588803552504731638649) (3366842598542074344610681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G021082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G021082F02LogH5_exact : hsum (q11EdgeS004G021082F02LogY ^ 2) 5 1 = q11EdgeS004G021082F02LogH5 := by
  have hBridge1 : q11EdgeS004G021082F02LogY = N3.frac (-364127455093) (1834895800459) := rfl
  have hInt2 : (1834895800459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834895800459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3366842598542074344610681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364127455093 : Int) * (-364127455093 : Int) * (3366842598542074344610681 : Int) = (132588803552504731638649 : Int) * 1834895800459 * 1834895800459 := rfl
  have hBridge6 : (q11EdgeS004G021082F02LogY * q11EdgeS004G021082F02LogY) = N3.frac (132588803552504731638649) (3366842598542074344610681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082F02LogY ^ 2) = (q11EdgeS004G021082F02LogY * q11EdgeS004G021082F02LogY) := pow_two q11EdgeS004G021082F02LogY
  have hBridge8 : (q11EdgeS004G021082F02LogY ^ 2) = N3.frac (132588803552504731638649) (3366842598542074344610681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G021082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3366842598542074344610681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132588803552504731638649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3366842598542074344610681 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G021082F02LogY ^ 2) * q11EdgeS004G021082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G021082F02LogY ^ 2) * q11EdgeS004G021082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G021082F02LogY ^ 2) * q11EdgeS004G021082F02LogH6)) = q11EdgeS004G021082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G021082F02LogY ^ 2) 5 0 q11EdgeS004G021082F02LogH6 q11EdgeS004G021082F02LogH5 q11EdgeS004G021082F02LogH6_exact hBridge32
theorem q11EdgeS004G021082F02LogH4_exact : hsum (q11EdgeS004G021082F02LogY ^ 2) 4 2 = q11EdgeS004G021082F02LogH4 := by
  have hBridge1 : q11EdgeS004G021082F02LogY = N3.frac (-364127455093) (1834895800459) := rfl
  have hInt2 : (1834895800459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834895800459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3366842598542074344610681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364127455093 : Int) * (-364127455093 : Int) * (3366842598542074344610681 : Int) = (132588803552504731638649 : Int) * 1834895800459 * 1834895800459 := rfl
  have hBridge6 : (q11EdgeS004G021082F02LogY * q11EdgeS004G021082F02LogY) = N3.frac (132588803552504731638649) (3366842598542074344610681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082F02LogY ^ 2) = (q11EdgeS004G021082F02LogY * q11EdgeS004G021082F02LogY) := pow_two q11EdgeS004G021082F02LogY
  have hBridge8 : (q11EdgeS004G021082F02LogY ^ 2) = N3.frac (132588803552504731638649) (3366842598542074344610681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082F02LogH4 = N3.frac (38228567815935360375465332) (333317417255665360116457419) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G021082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3366842598542074344610681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37035268583962817790717491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132588803552504731638649 : Int) * (1 : Int) * (37035268583962817790717491 : Int) = (132588803552504731638649 : Int) * 3366842598542074344610681 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G021082F02LogY ^ 2) * q11EdgeS004G021082F02LogH5) = N3.frac (132588803552504731638649) (37035268583962817790717491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37035268583962817790717491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (333317417255665360116457419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37035268583962817790717491 + (132588803552504731638649 : Int) * 9) * (333317417255665360116457419 : Int) = (38228567815935360375465332 : Int) * 9 * 37035268583962817790717491 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G021082F02LogY ^ 2) * q11EdgeS004G021082F02LogH5)) = N3.frac (38228567815935360375465332) (333317417255665360116457419) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (333317417255665360116457419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (333317417255665360116457419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38228567815935360375465332 : Int) * 333317417255665360116457419 = (38228567815935360375465332 : Int) * 333317417255665360116457419 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G021082F02LogY ^ 2) * q11EdgeS004G021082F02LogH5)) = q11EdgeS004G021082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G021082F02LogY ^ 2) 4 1 q11EdgeS004G021082F02LogH5 q11EdgeS004G021082F02LogH4 q11EdgeS004G021082F02LogH5_exact hBridge32
theorem q11EdgeS004G021082F02LogH3_exact : hsum (q11EdgeS004G021082F02LogY ^ 2) 3 3 = q11EdgeS004G021082F02LogH3 := by
  have hBridge1 : q11EdgeS004G021082F02LogY = N3.frac (-364127455093) (1834895800459) := rfl
  have hInt2 : (1834895800459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834895800459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3366842598542074344610681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364127455093 : Int) * (-364127455093 : Int) * (3366842598542074344610681 : Int) = (132588803552504731638649 : Int) * 1834895800459 * 1834895800459 := rfl
  have hBridge6 : (q11EdgeS004G021082F02LogY * q11EdgeS004G021082F02LogY) = N3.frac (132588803552504731638649) (3366842598542074344610681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082F02LogY ^ 2) = (q11EdgeS004G021082F02LogY * q11EdgeS004G021082F02LogY) := pow_two q11EdgeS004G021082F02LogY
  have hBridge8 : (q11EdgeS004G021082F02LogY ^ 2) = N3.frac (132588803552504731638649) (3366842598542074344610681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082F02LogH3 = N3.frac (1157708039730081820296697648596233970364050224807615) (7855590954766780482455021412386657711527455283646373) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G021082F02LogH4 = N3.frac (38228567815935360375465332) (333317417255665360116457419) := rfl
  have hInt19 : (3366842598542074344610681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (333317417255665360116457419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1122227279252397211779288773198093958789636469092339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132588803552504731638649 : Int) * (38228567815935360375465332 : Int) * (1122227279252397211779288773198093958789636469092339 : Int) = (5068680068240658359629839342591430224916250816468 : Int) * 3366842598542074344610681 * 333317417255665360116457419 := rfl
  have hBridge23 : ((q11EdgeS004G021082F02LogY ^ 2) * q11EdgeS004G021082F02LogH4) = N3.frac (5068680068240658359629839342591430224916250816468) (1122227279252397211779288773198093958789636469092339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1122227279252397211779288773198093958789636469092339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7855590954766780482455021412386657711527455283646373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1122227279252397211779288773198093958789636469092339 + (5068680068240658359629839342591430224916250816468 : Int) * 7) * (7855590954766780482455021412386657711527455283646373 : Int) = (1157708039730081820296697648596233970364050224807615 : Int) * 7 * 1122227279252397211779288773198093958789636469092339 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G021082F02LogY ^ 2) * q11EdgeS004G021082F02LogH4)) = N3.frac (1157708039730081820296697648596233970364050224807615) (7855590954766780482455021412386657711527455283646373) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7855590954766780482455021412386657711527455283646373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7855590954766780482455021412386657711527455283646373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1157708039730081820296697648596233970364050224807615 : Int) * 7855590954766780482455021412386657711527455283646373 = (1157708039730081820296697648596233970364050224807615 : Int) * 7855590954766780482455021412386657711527455283646373 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G021082F02LogY ^ 2) * q11EdgeS004G021082F02LogH4)) = q11EdgeS004G021082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G021082F02LogY ^ 2) 3 2 q11EdgeS004G021082F02LogH4 q11EdgeS004G021082F02LogH3 q11EdgeS004G021082F02LogH4_exact hBridge32
theorem q11EdgeS004G021082F02LogH2_exact : hsum (q11EdgeS004G021082F02LogY ^ 2) 2 4 = q11EdgeS004G021082F02LogH2 := by
  have hBridge1 : q11EdgeS004G021082F02LogY = N3.frac (-364127455093) (1834895800459) := rfl
  have hInt2 : (1834895800459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834895800459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3366842598542074344610681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364127455093 : Int) * (-364127455093 : Int) * (3366842598542074344610681 : Int) = (132588803552504731638649 : Int) * 1834895800459 * 1834895800459 := rfl
  have hBridge6 : (q11EdgeS004G021082F02LogY * q11EdgeS004G021082F02LogY) = N3.frac (132588803552504731638649) (3366842598542074344610681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082F02LogY ^ 2) = (q11EdgeS004G021082F02LogY * q11EdgeS004G021082F02LogY) := pow_two q11EdgeS004G021082F02LogY
  have hBridge8 : (q11EdgeS004G021082F02LogY ^ 2) = N3.frac (132588803552504731638649) (3366842598542074344610681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082F02LogH2 = N3.frac (27216033882485237809240231536476683500523234617619816206410774313775380270688) (132242691316153010009896770265461327717236989899936322317011467460133813550065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G021082F02LogH3 = N3.frac (1157708039730081820296697648596233970364050224807615) (7855590954766780482455021412386657711527455283646373) := rfl
  have hInt19 : (3366842598542074344610681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7855590954766780482455021412386657711527455283646373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (26448538263230602001979354053092265543447397979987264463402293492026762710013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132588803552504731638649 : Int) * (1157708039730081820296697648596233970364050224807615 : Int) * (26448538263230602001979354053092265543447397979987264463402293492026762710013 : Int) = (153499123850927161452175496676883591415167327526510348601696164349723512135 : Int) * 3366842598542074344610681 * 7855590954766780482455021412386657711527455283646373 := rfl
  have hBridge23 : ((q11EdgeS004G021082F02LogY ^ 2) * q11EdgeS004G021082F02LogH3) = N3.frac (153499123850927161452175496676883591415167327526510348601696164349723512135) (26448538263230602001979354053092265543447397979987264463402293492026762710013) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (26448538263230602001979354053092265543447397979987264463402293492026762710013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (132242691316153010009896770265461327717236989899936322317011467460133813550065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 26448538263230602001979354053092265543447397979987264463402293492026762710013 + (153499123850927161452175496676883591415167327526510348601696164349723512135 : Int) * 5) * (132242691316153010009896770265461327717236989899936322317011467460133813550065 : Int) = (27216033882485237809240231536476683500523234617619816206410774313775380270688 : Int) * 5 * 26448538263230602001979354053092265543447397979987264463402293492026762710013 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G021082F02LogY ^ 2) * q11EdgeS004G021082F02LogH3)) = N3.frac (27216033882485237809240231536476683500523234617619816206410774313775380270688) (132242691316153010009896770265461327717236989899936322317011467460133813550065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (132242691316153010009896770265461327717236989899936322317011467460133813550065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (132242691316153010009896770265461327717236989899936322317011467460133813550065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (27216033882485237809240231536476683500523234617619816206410774313775380270688 : Int) * 132242691316153010009896770265461327717236989899936322317011467460133813550065 = (27216033882485237809240231536476683500523234617619816206410774313775380270688 : Int) * 132242691316153010009896770265461327717236989899936322317011467460133813550065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G021082F02LogY ^ 2) * q11EdgeS004G021082F02LogH3)) = q11EdgeS004G021082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G021082F02LogY ^ 2) 2 3 q11EdgeS004G021082F02LogH3 q11EdgeS004G021082F02LogH2 q11EdgeS004G021082F02LogH3_exact hBridge32
theorem q11EdgeS004G021082F02LogH1_exact : hsum (q11EdgeS004G021082F02LogY ^ 2) 1 5 = q11EdgeS004G021082F02LogH1 := by
  have hBridge1 : q11EdgeS004G021082F02LogY = N3.frac (-364127455093) (1834895800459) := rfl
  have hInt2 : (1834895800459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834895800459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3366842598542074344610681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364127455093 : Int) * (-364127455093 : Int) * (3366842598542074344610681 : Int) = (132588803552504731638649 : Int) * 1834895800459 * 1834895800459 := rfl
  have hBridge6 : (q11EdgeS004G021082F02LogY * q11EdgeS004G021082F02LogY) = N3.frac (132588803552504731638649) (3366842598542074344610681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082F02LogY ^ 2) = (q11EdgeS004G021082F02LogY * q11EdgeS004G021082F02LogY) := pow_two q11EdgeS004G021082F02LogY
  have hBridge8 : (q11EdgeS004G021082F02LogY ^ 2) = N3.frac (132588803552504731638649) (3366842598542074344610681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082F02LogH1 = N3.frac (152021983526281151113474084786729854995567797253597671458673219334640312336886785502482104601065035267) (445240326469074009811997086192754827835254021098573815328604878490118954753352710761261773424927244265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G021082F02LogH2 = N3.frac (27216033882485237809240231536476683500523234617619816206410774313775380270688) (132242691316153010009896770265461327717236989899936322317011467460133813550065) := rfl
  have hInt19 : (3366842598542074344610681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (132242691316153010009896770265461327717236989899936322317011467460133813550065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (445240326469074009811997086192754827835254021098573815328604878490118954753352710761261773424927244265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132588803552504731638649 : Int) * (27216033882485237809240231536476683500523234617619816206410774313775380270688 : Int) * (445240326469074009811997086192754827835254021098573815328604878490118954753352710761261773424927244265 : Int) = (3608541369923147842808389389144912383816456887406399682471593171267327419102548582061513459422620512 : Int) * 3366842598542074344610681 * 132242691316153010009896770265461327717236989899936322317011467460133813550065 := rfl
  have hBridge23 : ((q11EdgeS004G021082F02LogY ^ 2) * q11EdgeS004G021082F02LogH2) = N3.frac (3608541369923147842808389389144912383816456887406399682471593171267327419102548582061513459422620512) (445240326469074009811997086192754827835254021098573815328604878490118954753352710761261773424927244265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (445240326469074009811997086192754827835254021098573815328604878490118954753352710761261773424927244265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (445240326469074009811997086192754827835254021098573815328604878490118954753352710761261773424927244265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 445240326469074009811997086192754827835254021098573815328604878490118954753352710761261773424927244265 + (3608541369923147842808389389144912383816456887406399682471593171267327419102548582061513459422620512 : Int) * 3) * (445240326469074009811997086192754827835254021098573815328604878490118954753352710761261773424927244265 : Int) = (152021983526281151113474084786729854995567797253597671458673219334640312336886785502482104601065035267 : Int) * 3 * 445240326469074009811997086192754827835254021098573815328604878490118954753352710761261773424927244265 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G021082F02LogY ^ 2) * q11EdgeS004G021082F02LogH2)) = N3.frac (152021983526281151113474084786729854995567797253597671458673219334640312336886785502482104601065035267) (445240326469074009811997086192754827835254021098573815328604878490118954753352710761261773424927244265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (445240326469074009811997086192754827835254021098573815328604878490118954753352710761261773424927244265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (445240326469074009811997086192754827835254021098573815328604878490118954753352710761261773424927244265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (152021983526281151113474084786729854995567797253597671458673219334640312336886785502482104601065035267 : Int) * 445240326469074009811997086192754827835254021098573815328604878490118954753352710761261773424927244265 = (152021983526281151113474084786729854995567797253597671458673219334640312336886785502482104601065035267 : Int) * 445240326469074009811997086192754827835254021098573815328604878490118954753352710761261773424927244265 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G021082F02LogY ^ 2) * q11EdgeS004G021082F02LogH2)) = q11EdgeS004G021082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G021082F02LogY ^ 2) 1 4 q11EdgeS004G021082F02LogH2 q11EdgeS004G021082F02LogH1 q11EdgeS004G021082F02LogH2_exact hBridge32
theorem q11EdgeS004G021082F02LogH0_exact : hsum (q11EdgeS004G021082F02LogY ^ 2) 0 6 = q11EdgeS004G021082F02LogH0 := by
  have hBridge1 : q11EdgeS004G021082F02LogY = N3.frac (-364127455093) (1834895800459) := rfl
  have hInt2 : (1834895800459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834895800459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3366842598542074344610681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364127455093 : Int) * (-364127455093 : Int) * (3366842598542074344610681 : Int) = (132588803552504731638649 : Int) * 1834895800459 * 1834895800459 := rfl
  have hBridge6 : (q11EdgeS004G021082F02LogY * q11EdgeS004G021082F02LogY) = N3.frac (132588803552504731638649) (3366842598542074344610681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082F02LogY ^ 2) = (q11EdgeS004G021082F02LogY * q11EdgeS004G021082F02LogY) := pow_two q11EdgeS004G021082F02LogY
  have hBridge8 : (q11EdgeS004G021082F02LogY ^ 2) = N3.frac (132588803552504731638649) (3366842598542074344610681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082F02LogH0 = N3.frac (1519210510654286866093631431867182364865996974052531682952583238468925148405334777831491004303454293504649679355650563500228748) (1499054097744858664014670699210393062539738587830375053073364593949475209012241188590902832890334304244145370709585631614994465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G021082F02LogH1 = N3.frac (152021983526281151113474084786729854995567797253597671458673219334640312336886785502482104601065035267) (445240326469074009811997086192754827835254021098573815328604878490118954753352710761261773424927244265) := rfl
  have hInt19 : (3366842598542074344610681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (445240326469074009811997086192754827835254021098573815328604878490118954753352710761261773424927244265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1499054097744858664014670699210393062539738587830375053073364593949475209012241188590902832890334304244145370709585631614994465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132588803552504731638649 : Int) * (152021983526281151113474084786729854995567797253597671458673219334640312336886785502482104601065035267 : Int) * (1499054097744858664014670699210393062539738587830375053073364593949475209012241188590902832890334304244145370709585631614994465 : Int) = (20156412909428202078960732656789302326258386222156629879218644519449939393093589240588171413119989260504308646064931885234283 : Int) * 3366842598542074344610681 * 445240326469074009811997086192754827835254021098573815328604878490118954753352710761261773424927244265 := rfl
  have hBridge23 : ((q11EdgeS004G021082F02LogY ^ 2) * q11EdgeS004G021082F02LogH1) = N3.frac (20156412909428202078960732656789302326258386222156629879218644519449939393093589240588171413119989260504308646064931885234283) (1499054097744858664014670699210393062539738587830375053073364593949475209012241188590902832890334304244145370709585631614994465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1499054097744858664014670699210393062539738587830375053073364593949475209012241188590902832890334304244145370709585631614994465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1499054097744858664014670699210393062539738587830375053073364593949475209012241188590902832890334304244145370709585631614994465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1499054097744858664014670699210393062539738587830375053073364593949475209012241188590902832890334304244145370709585631614994465 + (20156412909428202078960732656789302326258386222156629879218644519449939393093589240588171413119989260504308646064931885234283 : Int) * 1) * (1499054097744858664014670699210393062539738587830375053073364593949475209012241188590902832890334304244145370709585631614994465 : Int) = (1519210510654286866093631431867182364865996974052531682952583238468925148405334777831491004303454293504649679355650563500228748 : Int) * 1 * 1499054097744858664014670699210393062539738587830375053073364593949475209012241188590902832890334304244145370709585631614994465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G021082F02LogY ^ 2) * q11EdgeS004G021082F02LogH1)) = N3.frac (1519210510654286866093631431867182364865996974052531682952583238468925148405334777831491004303454293504649679355650563500228748) (1499054097744858664014670699210393062539738587830375053073364593949475209012241188590902832890334304244145370709585631614994465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1499054097744858664014670699210393062539738587830375053073364593949475209012241188590902832890334304244145370709585631614994465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1499054097744858664014670699210393062539738587830375053073364593949475209012241188590902832890334304244145370709585631614994465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1519210510654286866093631431867182364865996974052531682952583238468925148405334777831491004303454293504649679355650563500228748 : Int) * 1499054097744858664014670699210393062539738587830375053073364593949475209012241188590902832890334304244145370709585631614994465 = (1519210510654286866093631431867182364865996974052531682952583238468925148405334777831491004303454293504649679355650563500228748 : Int) * 1499054097744858664014670699210393062539738587830375053073364593949475209012241188590902832890334304244145370709585631614994465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G021082F02LogY ^ 2) * q11EdgeS004G021082F02LogH1)) = q11EdgeS004G021082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G021082F02LogY ^ 2) 0 5 q11EdgeS004G021082F02LogH1 q11EdgeS004G021082F02LogH0 q11EdgeS004G021082F02LogH1_exact hBridge32
theorem q11EdgeS004G021082F02LogP0_exact : (q11EdgeS004G021082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G021082F02LogP0 := by
  have hBridge1 : q11EdgeS004G021082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G021082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G021082F02LogP1_exact : (q11EdgeS004G021082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G021082F02LogP1 := by
  have hBridge1 : q11EdgeS004G021082F02LogP1 = N3.frac (132588803552504731638649) (3366842598542074344610681) := rfl
  have hBridge2 : q11EdgeS004G021082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G021082F02LogY = N3.frac (-364127455093) (1834895800459) := rfl
  have hInt4 : (1834895800459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834895800459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3366842598542074344610681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364127455093 : Int) * (-364127455093 : Int) * (3366842598542074344610681 : Int) = (132588803552504731638649 : Int) * 1834895800459 * 1834895800459 := rfl
  have hBridge8 : (q11EdgeS004G021082F02LogY * q11EdgeS004G021082F02LogY) = N3.frac (132588803552504731638649) (3366842598542074344610681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082F02LogY ^ 2) = (q11EdgeS004G021082F02LogY * q11EdgeS004G021082F02LogY) := pow_two q11EdgeS004G021082F02LogY
  have hBridge10 : (q11EdgeS004G021082F02LogY ^ 2) = N3.frac (132588803552504731638649) (3366842598542074344610681) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3366842598542074344610681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3366842598542074344610681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (132588803552504731638649 : Int) * (3366842598542074344610681 : Int) = (132588803552504731638649 : Int) * 1 * 3366842598542074344610681 := rfl
  have hBridge15 : (q11EdgeS004G021082F02LogP0 * (q11EdgeS004G021082F02LogY ^ 2)) = N3.frac (132588803552504731638649) (3366842598542074344610681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3366842598542074344610681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3366842598542074344610681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (132588803552504731638649 : Int) * 3366842598542074344610681 = (132588803552504731638649 : Int) * 3366842598542074344610681 := rfl
  have hBridge19 : (q11EdgeS004G021082F02LogP0 * (q11EdgeS004G021082F02LogY ^ 2)) = q11EdgeS004G021082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082F02LogY ^ 2) 0 q11EdgeS004G021082F02LogP0 q11EdgeS004G021082F02LogP1 q11EdgeS004G021082F02LogP0_exact hBridge19
theorem q11EdgeS004G021082F02LogP2_exact : (q11EdgeS004G021082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G021082F02LogP2 := by
  have hBridge1 : q11EdgeS004G021082F02LogP2 = N3.frac (17579790827484691344870877377389549304710545201) (11335629083357547593730189628263575341309459283761) := rfl
  have hBridge2 : q11EdgeS004G021082F02LogP1 = N3.frac (132588803552504731638649) (3366842598542074344610681) := rfl
  have hBridge3 : q11EdgeS004G021082F02LogY = N3.frac (-364127455093) (1834895800459) := rfl
  have hInt4 : (1834895800459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834895800459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3366842598542074344610681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364127455093 : Int) * (-364127455093 : Int) * (3366842598542074344610681 : Int) = (132588803552504731638649 : Int) * 1834895800459 * 1834895800459 := rfl
  have hBridge8 : (q11EdgeS004G021082F02LogY * q11EdgeS004G021082F02LogY) = N3.frac (132588803552504731638649) (3366842598542074344610681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082F02LogY ^ 2) = (q11EdgeS004G021082F02LogY * q11EdgeS004G021082F02LogY) := pow_two q11EdgeS004G021082F02LogY
  have hBridge10 : (q11EdgeS004G021082F02LogY ^ 2) = N3.frac (132588803552504731638649) (3366842598542074344610681) := hBridge9.trans hBridge8
  have hInt11 : (3366842598542074344610681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3366842598542074344610681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11335629083357547593730189628263575341309459283761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (132588803552504731638649 : Int) * (132588803552504731638649 : Int) * (11335629083357547593730189628263575341309459283761 : Int) = (17579790827484691344870877377389549304710545201 : Int) * 3366842598542074344610681 * 3366842598542074344610681 := rfl
  have hBridge15 : (q11EdgeS004G021082F02LogP1 * (q11EdgeS004G021082F02LogY ^ 2)) = N3.frac (17579790827484691344870877377389549304710545201) (11335629083357547593730189628263575341309459283761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11335629083357547593730189628263575341309459283761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11335629083357547593730189628263575341309459283761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17579790827484691344870877377389549304710545201 : Int) * 11335629083357547593730189628263575341309459283761 = (17579790827484691344870877377389549304710545201 : Int) * 11335629083357547593730189628263575341309459283761 := rfl
  have hBridge19 : (q11EdgeS004G021082F02LogP1 * (q11EdgeS004G021082F02LogY ^ 2)) = q11EdgeS004G021082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082F02LogY ^ 2) 1 q11EdgeS004G021082F02LogP1 q11EdgeS004G021082F02LogP2 q11EdgeS004G021082F02LogP1_exact hBridge19
theorem q11EdgeS004G021082F02LogP3_exact : (q11EdgeS004G021082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G021082F02LogP3 := by
  have hBridge1 : q11EdgeS004G021082F02LogP3 = N3.frac (2330883432519492339643902451326042584860092836680779486045930913073449) (38165278879120637809494017392629531808726404011525634146323655832650451241) := rfl
  have hBridge2 : q11EdgeS004G021082F02LogP2 = N3.frac (17579790827484691344870877377389549304710545201) (11335629083357547593730189628263575341309459283761) := rfl
  have hBridge3 : q11EdgeS004G021082F02LogY = N3.frac (-364127455093) (1834895800459) := rfl
  have hInt4 : (1834895800459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834895800459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3366842598542074344610681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364127455093 : Int) * (-364127455093 : Int) * (3366842598542074344610681 : Int) = (132588803552504731638649 : Int) * 1834895800459 * 1834895800459 := rfl
  have hBridge8 : (q11EdgeS004G021082F02LogY * q11EdgeS004G021082F02LogY) = N3.frac (132588803552504731638649) (3366842598542074344610681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082F02LogY ^ 2) = (q11EdgeS004G021082F02LogY * q11EdgeS004G021082F02LogY) := pow_two q11EdgeS004G021082F02LogY
  have hBridge10 : (q11EdgeS004G021082F02LogY ^ 2) = N3.frac (132588803552504731638649) (3366842598542074344610681) := hBridge9.trans hBridge8
  have hInt11 : (11335629083357547593730189628263575341309459283761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3366842598542074344610681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (38165278879120637809494017392629531808726404011525634146323655832650451241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17579790827484691344870877377389549304710545201 : Int) * (132588803552504731638649 : Int) * (38165278879120637809494017392629531808726404011525634146323655832650451241 : Int) = (2330883432519492339643902451326042584860092836680779486045930913073449 : Int) * 11335629083357547593730189628263575341309459283761 * 3366842598542074344610681 := rfl
  have hBridge15 : (q11EdgeS004G021082F02LogP2 * (q11EdgeS004G021082F02LogY ^ 2)) = N3.frac (2330883432519492339643902451326042584860092836680779486045930913073449) (38165278879120637809494017392629531808726404011525634146323655832650451241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (38165278879120637809494017392629531808726404011525634146323655832650451241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (38165278879120637809494017392629531808726404011525634146323655832650451241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2330883432519492339643902451326042584860092836680779486045930913073449 : Int) * 38165278879120637809494017392629531808726404011525634146323655832650451241 = (2330883432519492339643902451326042584860092836680779486045930913073449 : Int) * 38165278879120637809494017392629531808726404011525634146323655832650451241 := rfl
  have hBridge19 : (q11EdgeS004G021082F02LogP2 * (q11EdgeS004G021082F02LogY ^ 2)) = q11EdgeS004G021082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082F02LogY ^ 2) 2 q11EdgeS004G021082F02LogP2 q11EdgeS004G021082F02LogP3 q11EdgeS004G021082F02LogP2_exact hBridge19
theorem q11EdgeS004G021082F02LogP4_exact : (q11EdgeS004G021082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G021082F02LogP4 := by
  have hBridge1 : q11EdgeS004G021082F02LogP4 = N3.frac (309049045538114888846209612936741971935000039963975081305439615646574104747525054690664130401) (128496486715461474693217052292281335594589905078953482057317425249673580015397607723307871118305121) := rfl
  have hBridge2 : q11EdgeS004G021082F02LogP3 = N3.frac (2330883432519492339643902451326042584860092836680779486045930913073449) (38165278879120637809494017392629531808726404011525634146323655832650451241) := rfl
  have hBridge3 : q11EdgeS004G021082F02LogY = N3.frac (-364127455093) (1834895800459) := rfl
  have hInt4 : (1834895800459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834895800459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3366842598542074344610681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364127455093 : Int) * (-364127455093 : Int) * (3366842598542074344610681 : Int) = (132588803552504731638649 : Int) * 1834895800459 * 1834895800459 := rfl
  have hBridge8 : (q11EdgeS004G021082F02LogY * q11EdgeS004G021082F02LogY) = N3.frac (132588803552504731638649) (3366842598542074344610681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082F02LogY ^ 2) = (q11EdgeS004G021082F02LogY * q11EdgeS004G021082F02LogY) := pow_two q11EdgeS004G021082F02LogY
  have hBridge10 : (q11EdgeS004G021082F02LogY ^ 2) = N3.frac (132588803552504731638649) (3366842598542074344610681) := hBridge9.trans hBridge8
  have hInt11 : (38165278879120637809494017392629531808726404011525634146323655832650451241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3366842598542074344610681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (128496486715461474693217052292281335594589905078953482057317425249673580015397607723307871118305121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2330883432519492339643902451326042584860092836680779486045930913073449 : Int) * (132588803552504731638649 : Int) * (128496486715461474693217052292281335594589905078953482057317425249673580015397607723307871118305121 : Int) = (309049045538114888846209612936741971935000039963975081305439615646574104747525054690664130401 : Int) * 38165278879120637809494017392629531808726404011525634146323655832650451241 * 3366842598542074344610681 := rfl
  have hBridge15 : (q11EdgeS004G021082F02LogP3 * (q11EdgeS004G021082F02LogY ^ 2)) = N3.frac (309049045538114888846209612936741971935000039963975081305439615646574104747525054690664130401) (128496486715461474693217052292281335594589905078953482057317425249673580015397607723307871118305121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (128496486715461474693217052292281335594589905078953482057317425249673580015397607723307871118305121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (128496486715461474693217052292281335594589905078953482057317425249673580015397607723307871118305121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (309049045538114888846209612936741971935000039963975081305439615646574104747525054690664130401 : Int) * 128496486715461474693217052292281335594589905078953482057317425249673580015397607723307871118305121 = (309049045538114888846209612936741971935000039963975081305439615646574104747525054690664130401 : Int) * 128496486715461474693217052292281335594589905078953482057317425249673580015397607723307871118305121 := rfl
  have hBridge19 : (q11EdgeS004G021082F02LogP3 * (q11EdgeS004G021082F02LogY ^ 2)) = q11EdgeS004G021082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082F02LogY ^ 2) 3 q11EdgeS004G021082F02LogP3 q11EdgeS004G021082F02LogP4 q11EdgeS004G021082F02LogP3_exact hBridge19
theorem q11EdgeS004G021082F02LogP5_exact : (q11EdgeS004G021082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G021082F02LogP5 := by
  have hBridge1 : q11EdgeS004G021082F02LogP5 = N3.frac (40976443186942203956813764459317410990692915416569689351717058537677096979462486122110751005432302234691383347468249) (432627445236611447046081009873129310978279534727380967697940719754538299859232666260000817572968053172913526900313313597401) := rfl
  have hBridge2 : q11EdgeS004G021082F02LogP4 = N3.frac (309049045538114888846209612936741971935000039963975081305439615646574104747525054690664130401) (128496486715461474693217052292281335594589905078953482057317425249673580015397607723307871118305121) := rfl
  have hBridge3 : q11EdgeS004G021082F02LogY = N3.frac (-364127455093) (1834895800459) := rfl
  have hInt4 : (1834895800459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834895800459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3366842598542074344610681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364127455093 : Int) * (-364127455093 : Int) * (3366842598542074344610681 : Int) = (132588803552504731638649 : Int) * 1834895800459 * 1834895800459 := rfl
  have hBridge8 : (q11EdgeS004G021082F02LogY * q11EdgeS004G021082F02LogY) = N3.frac (132588803552504731638649) (3366842598542074344610681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082F02LogY ^ 2) = (q11EdgeS004G021082F02LogY * q11EdgeS004G021082F02LogY) := pow_two q11EdgeS004G021082F02LogY
  have hBridge10 : (q11EdgeS004G021082F02LogY ^ 2) = N3.frac (132588803552504731638649) (3366842598542074344610681) := hBridge9.trans hBridge8
  have hInt11 : (128496486715461474693217052292281335594589905078953482057317425249673580015397607723307871118305121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3366842598542074344610681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (432627445236611447046081009873129310978279534727380967697940719754538299859232666260000817572968053172913526900313313597401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (309049045538114888846209612936741971935000039963975081305439615646574104747525054690664130401 : Int) * (132588803552504731638649 : Int) * (432627445236611447046081009873129310978279534727380967697940719754538299859232666260000817572968053172913526900313313597401 : Int) = (40976443186942203956813764459317410990692915416569689351717058537677096979462486122110751005432302234691383347468249 : Int) * 128496486715461474693217052292281335594589905078953482057317425249673580015397607723307871118305121 * 3366842598542074344610681 := rfl
  have hBridge15 : (q11EdgeS004G021082F02LogP4 * (q11EdgeS004G021082F02LogY ^ 2)) = N3.frac (40976443186942203956813764459317410990692915416569689351717058537677096979462486122110751005432302234691383347468249) (432627445236611447046081009873129310978279534727380967697940719754538299859232666260000817572968053172913526900313313597401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (432627445236611447046081009873129310978279534727380967697940719754538299859232666260000817572968053172913526900313313597401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (432627445236611447046081009873129310978279534727380967697940719754538299859232666260000817572968053172913526900313313597401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (40976443186942203956813764459317410990692915416569689351717058537677096979462486122110751005432302234691383347468249 : Int) * 432627445236611447046081009873129310978279534727380967697940719754538299859232666260000817572968053172913526900313313597401 = (40976443186942203956813764459317410990692915416569689351717058537677096979462486122110751005432302234691383347468249 : Int) * 432627445236611447046081009873129310978279534727380967697940719754538299859232666260000817572968053172913526900313313597401 := rfl
  have hBridge19 : (q11EdgeS004G021082F02LogP4 * (q11EdgeS004G021082F02LogY ^ 2)) = q11EdgeS004G021082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082F02LogY ^ 2) 4 q11EdgeS004G021082F02LogP4 q11EdgeS004G021082F02LogP5 q11EdgeS004G021082F02LogP4_exact hBridge19
theorem q11EdgeS004G021082F02LogP6_exact : (q11EdgeS004G021082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G021082F02LogP6 := by
  have hBridge1 : q11EdgeS004G021082F02LogP6 = N3.frac (5433017575993850799323650298188813884822698256871059424858639682092350039277132167862550037566086386696218296212144229710188728263268755601) (1456588511921051847926396248824644556055442481937821916813385793598157794335137270956778139522092755205348210971335686109164007271585661840918440081) := rfl
  have hBridge2 : q11EdgeS004G021082F02LogP5 = N3.frac (40976443186942203956813764459317410990692915416569689351717058537677096979462486122110751005432302234691383347468249) (432627445236611447046081009873129310978279534727380967697940719754538299859232666260000817572968053172913526900313313597401) := rfl
  have hBridge3 : q11EdgeS004G021082F02LogY = N3.frac (-364127455093) (1834895800459) := rfl
  have hInt4 : (1834895800459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834895800459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3366842598542074344610681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364127455093 : Int) * (-364127455093 : Int) * (3366842598542074344610681 : Int) = (132588803552504731638649 : Int) * 1834895800459 * 1834895800459 := rfl
  have hBridge8 : (q11EdgeS004G021082F02LogY * q11EdgeS004G021082F02LogY) = N3.frac (132588803552504731638649) (3366842598542074344610681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082F02LogY ^ 2) = (q11EdgeS004G021082F02LogY * q11EdgeS004G021082F02LogY) := pow_two q11EdgeS004G021082F02LogY
  have hBridge10 : (q11EdgeS004G021082F02LogY ^ 2) = N3.frac (132588803552504731638649) (3366842598542074344610681) := hBridge9.trans hBridge8
  have hInt11 : (432627445236611447046081009873129310978279534727380967697940719754538299859232666260000817572968053172913526900313313597401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3366842598542074344610681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1456588511921051847926396248824644556055442481937821916813385793598157794335137270956778139522092755205348210971335686109164007271585661840918440081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40976443186942203956813764459317410990692915416569689351717058537677096979462486122110751005432302234691383347468249 : Int) * (132588803552504731638649 : Int) * (1456588511921051847926396248824644556055442481937821916813385793598157794335137270956778139522092755205348210971335686109164007271585661840918440081 : Int) = (5433017575993850799323650298188813884822698256871059424858639682092350039277132167862550037566086386696218296212144229710188728263268755601 : Int) * 432627445236611447046081009873129310978279534727380967697940719754538299859232666260000817572968053172913526900313313597401 * 3366842598542074344610681 := rfl
  have hBridge15 : (q11EdgeS004G021082F02LogP5 * (q11EdgeS004G021082F02LogY ^ 2)) = N3.frac (5433017575993850799323650298188813884822698256871059424858639682092350039277132167862550037566086386696218296212144229710188728263268755601) (1456588511921051847926396248824644556055442481937821916813385793598157794335137270956778139522092755205348210971335686109164007271585661840918440081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1456588511921051847926396248824644556055442481937821916813385793598157794335137270956778139522092755205348210971335686109164007271585661840918440081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1456588511921051847926396248824644556055442481937821916813385793598157794335137270956778139522092755205348210971335686109164007271585661840918440081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5433017575993850799323650298188813884822698256871059424858639682092350039277132167862550037566086386696218296212144229710188728263268755601 : Int) * 1456588511921051847926396248824644556055442481937821916813385793598157794335137270956778139522092755205348210971335686109164007271585661840918440081 = (5433017575993850799323650298188813884822698256871059424858639682092350039277132167862550037566086386696218296212144229710188728263268755601 : Int) * 1456588511921051847926396248824644556055442481937821916813385793598157794335137270956778139522092755205348210971335686109164007271585661840918440081 := rfl
  have hBridge19 : (q11EdgeS004G021082F02LogP5 * (q11EdgeS004G021082F02LogY ^ 2)) = q11EdgeS004G021082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082F02LogY ^ 2) 5 q11EdgeS004G021082F02LogP5 q11EdgeS004G021082F02LogP6 q11EdgeS004G021082F02LogP5_exact hBridge19
def q11EdgeS004G021082F02LogPositive : QI := ⟨((1684181093379 : Rat) / 549755813888), ((3368362190149 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G021082F02LogPositive_exact : logPos q11EdgeS004G021082F02LogArgument q11EdgeS004G021082F02LogK = q11EdgeS004G021082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G021082F02LogArgument q11EdgeS004G021082F02LogK q11EdgeS004G021082F02LogDown q11EdgeS004G021082F02LogUp q11EdgeS004G021082F02LogY q11EdgeS004G021082F02LogH0 q11EdgeS004G021082F02LogP6 q11EdgeS004G021082F02LogPositive
    q11EdgeS004G021082F02LogDown_exact q11EdgeS004G021082F02LogUp_exact q11EdgeS004G021082F02LogY_exact q11EdgeS004G021082F02LogH0_exact q11EdgeS004G021082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G021082F02LogDown = N3.frac (735384172683) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G021082F02LogUp = N3.frac (183846043171) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G021082F02LogY = N3.frac (-364127455093) (1834895800459) := rfl
  have hBridge7 : q11EdgeS004G021082F02LogH0 = N3.frac (1519210510654286866093631431867182364865996974052531682952583238468925148405334777831491004303454293504649679355650563500228748) (1499054097744858664014670699210393062539738587830375053073364593949475209012241188590902832890334304244145370709585631614994465) := rfl
  have hBridge8 : q11EdgeS004G021082F02LogP6 = N3.frac (5433017575993850799323650298188813884822698256871059424858639682092350039277132167862550037566086386696218296212144229710188728263268755601) (1456588511921051847926396248824644556055442481937821916813385793598157794335137270956778139522092755205348210971335686109164007271585661840918440081) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (735384172683 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 735384172682 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G021082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1834895800459 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1834895800458 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-364127455093 : Int) * 1 < (0 : Int) * 1834895800459 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 364127455092 rfl
  have hBridge16 : q11EdgeS004G021082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G021082F02LogY) = N3.frac (364127455093) (1834895800459) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-364127455093) (1834895800459))
  have hInt18 : (1834895800459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1499054097744858664014670699210393062539738587830375053073364593949475209012241188590902832890334304244145370709585631614994465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2750608068612896465059020531146947397740874083613626309123235934667271821843492626469074231841800675750167960952524420346400365763029459435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-364127455093 : Int) * (1519210510654286866093631431867182364865996974052531682952583238468925148405334777831491004303454293504649679355650563500228748 : Int) * (2750608068612896465059020531146947397740874083613626309123235934667271821843492626469074231841800675750167960952524420346400365763029459435 : Int) = (-553186256995082438881448483540510735703184854131987116607276466813938052051941899876467372590739523002892367706271499736729688332597613564 : Int) * 1834895800459 * 1499054097744858664014670699210393062539738587830375053073364593949475209012241188590902832890334304244145370709585631614994465 := rfl
  have hBridge22 : (q11EdgeS004G021082F02LogY * q11EdgeS004G021082F02LogH0) = N3.frac (-553186256995082438881448483540510735703184854131987116607276466813938052051941899876467372590739523002892367706271499736729688332597613564) (2750608068612896465059020531146947397740874083613626309123235934667271821843492626469074231841800675750167960952524420346400365763029459435) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2750608068612896465059020531146947397740874083613626309123235934667271821843492626469074231841800675750167960952524420346400365763029459435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2750608068612896465059020531146947397740874083613626309123235934667271821843492626469074231841800675750167960952524420346400365763029459435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-553186256995082438881448483540510735703184854131987116607276466813938052051941899876467372590739523002892367706271499736729688332597613564 : Int) * (2750608068612896465059020531146947397740874083613626309123235934667271821843492626469074231841800675750167960952524420346400365763029459435 : Int) = (-1106372513990164877762896967081021471406369708263974233214552933627876104103883799752934745181479046005784735412542999473459376665195227128 : Int) * 1 * 2750608068612896465059020531146947397740874083613626309123235934667271821843492626469074231841800675750167960952524420346400365763029459435 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G021082F02LogY * q11EdgeS004G021082F02LogH0)) = N3.frac (-1106372513990164877762896967081021471406369708263974233214552933627876104103883799752934745181479046005784735412542999473459376665195227128) (2750608068612896465059020531146947397740874083613626309123235934667271821843492626469074231841800675750167960952524420346400365763029459435) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1834895800459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1456588511921051847926396248824644556055442481937821916813385793598157794335137270956778139522092755205348210971335686109164007271585661840918440081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2672688143520762094314145984302311110609507828478733395518291236270270703824361598501882197110063169777362144488072599667666458377908269589779332632160123797179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (364127455093 : Int) * (5433017575993850799323650298188813884822698256871059424858639682092350039277132167862550037566086386696218296212144229710188728263268755601 : Int) * (2672688143520762094314145984302311110609507828478733395518291236270270703824361598501882197110063169777362144488072599667666458377908269589779332632160123797179 : Int) = (1978310863422180621774864628726583387080711933795906069416548728714149985205720729635196426600310583791485860286912520005035822555238173686493119725893 : Int) * 1834895800459 * 1456588511921051847926396248824644556055442481937821916813385793598157794335137270956778139522092755205348210971335686109164007271585661840918440081 := rfl
  have hBridge32 : ((-q11EdgeS004G021082F02LogY) * q11EdgeS004G021082F02LogP6) = N3.frac (1978310863422180621774864628726583387080711933795906069416548728714149985205720729635196426600310583791485860286912520005035822555238173686493119725893) (2672688143520762094314145984302311110609507828478733395518291236270270703824361598501882197110063169777362144488072599667666458377908269589779332632160123797179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1834895800459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1834895800459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3366842598542074344610681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-364127455093 : Int) * (-364127455093 : Int) * (3366842598542074344610681 : Int) = (132588803552504731638649 : Int) * 1834895800459 * 1834895800459 := rfl
  have hBridge37 : (q11EdgeS004G021082F02LogY * q11EdgeS004G021082F02LogY) = N3.frac (132588803552504731638649) (3366842598542074344610681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G021082F02LogY ^ 2) = (q11EdgeS004G021082F02LogY * q11EdgeS004G021082F02LogY) := pow_two q11EdgeS004G021082F02LogY
  have hBridge39 : (q11EdgeS004G021082F02LogY ^ 2) = N3.frac (132588803552504731638649) (3366842598542074344610681) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3366842598542074344610681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3366842598542074344610681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3366842598542074344610681 - (132588803552504731638649 : Int) * 1) * (3366842598542074344610681 : Int) = (3234253794989569612972032 : Int) * 1 * 3366842598542074344610681 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G021082F02LogY ^ 2)) = N3.frac (3234253794989569612972032) (3366842598542074344610681) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2672688143520762094314145984302311110609507828478733395518291236270270703824361598501882197110063169777362144488072599667666458377908269589779332632160123797179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3366842598542074344610681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2567435666505105590574700716323367178497321076508606100075986059777764233763184675109761571322371135824421479843297741093334540171827494087835276433198193573888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3234253794989569612972032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1978310863422180621774864628726583387080711933795906069416548728714149985205720729635196426600310583791485860286912520005035822555238173686493119725893 : Int) * 3366842598542074344610681 * (2567435666505105590574700716323367178497321076508606100075986059777764233763184675109761571322371135824421479843297741093334540171827494087835276433198193573888 : Int) = (1978310863422180621774864628726583387080711933795906069416548728714149985205720729635196426600310583791485860286912520005035822555238173686493119725893 : Int) * 2672688143520762094314145984302311110609507828478733395518291236270270703824361598501882197110063169777362144488072599667666458377908269589779332632160123797179 * (3234253794989569612972032 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G021082F02LogY) * q11EdgeS004G021082F02LogP6) / ((1 : Rat) - (q11EdgeS004G021082F02LogY ^ 2))) = N3.frac (1978310863422180621774864628726583387080711933795906069416548728714149985205720729635196426600310583791485860286912520005035822555238173686493119725893) (2567435666505105590574700716323367178497321076508606100075986059777764233763184675109761571322371135824421479843297741093334540171827494087835276433198193573888) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2567435666505105590574700716323367178497321076508606100075986059777764233763184675109761571322371135824421479843297741093334540171827494087835276433198193573888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1283717833252552795287350358161683589248660538254303050037993029888882116881592337554880785661185567912210739921648870546667270085913747043917638216599096786944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1978310863422180621774864628726583387080711933795906069416548728714149985205720729635196426600310583791485860286912520005035822555238173686493119725893 : Int) * (1283717833252552795287350358161683589248660538254303050037993029888882116881592337554880785661185567912210739921648870546667270085913747043917638216599096786944 : Int) = (1978310863422180621774864628726583387080711933795906069416548728714149985205720729635196426600310583791485860286912520005035822555238173686493119725893 : Int) * 1 * 2567435666505105590574700716323367178497321076508606100075986059777764233763184675109761571322371135824421479843297741093334540171827494087835276433198193573888 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G021082F02LogY) * q11EdgeS004G021082F02LogP6) / ((1 : Rat) - (q11EdgeS004G021082F02LogY ^ 2)))) = N3.frac (1978310863422180621774864628726583387080711933795906069416548728714149985205720729635196426600310583791485860286912520005035822555238173686493119725893) (1283717833252552795287350358161683589248660538254303050037993029888882116881592337554880785661185567912210739921648870546667270085913747043917638216599096786944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS004G021082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS004G021082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G021082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G021082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((183846043171 : Int) * 1099511627776 - (735384172683 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G021082F02LogUp - q11EdgeS004G021082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (735384172683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (735384172683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (735384172683 : Int) = (1 : Int) * 1099511627776 * (735384172683 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G021082F02LogUp - q11EdgeS004G021082F02LogDown) / q11EdgeS004G021082F02LogDown) = N3.frac (1) (735384172683) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (2750608068612896465059020531146947397740874083613626309123235934667271821843492626469074231841800675750167960952524420346400365763029459435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1283717833252552795287350358161683589248660538254303050037993029888882116881592337554880785661185567912210739921648870546667270085913747043917638216599096786944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1482694097406698478556889663676744545582202921683720022793881949521658844998239149875887307438669330938603404609504445481400696949230377835724872140171956788920320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1106372513990164877762896967081021471406369708263974233214552933627876104103883799752934745181479046005784735412542999473459376665195227128 : Int) * 1283717833252552795287350358161683589248660538254303050037993029888882116881592337554880785661185567912210739921648870546667270085913747043917638216599096786944 - (1978310863422180621774864628726583387080711933795906069416548728714149985205720729635196426600310583791485860286912520005035822555238173686493119725893 : Int) * 2750608068612896465059020531146947397740874083613626309123235934667271821843492626469074231841800675750167960952524420346400365763029459435) * (1482694097406698478556889663676744545582202921683720022793881949521658844998239149875887307438669330938603404609504445481400696949230377835724872140171956788920320 : Int) = (-596381585959089289763008162422574000423117345319622557987908039743306870832098662144005613874739461451310321250103058908047923128995562987625171151887866842020431 : Int) * 2750608068612896465059020531146947397740874083613626309123235934667271821843492626469074231841800675750167960952524420346400365763029459435 * 1283717833252552795287350358161683589248660538254303050037993029888882116881592337554880785661185567912210739921648870546667270085913747043917638216599096786944 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G021082F02LogY * q11EdgeS004G021082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G021082F02LogY) * q11EdgeS004G021082F02LogP6) / ((1 : Rat) - (q11EdgeS004G021082F02LogY ^ 2))))) = N3.frac (-596381585959089289763008162422574000423117345319622557987908039743306870832098662144005613874739461451310321250103058908047923128995562987625171151887866842020431) (1482694097406698478556889663676744545582202921683720022793881949521658844998239149875887307438669330938603404609504445481400696949230377835724872140171956788920320) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G021082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1482694097406698478556889663676744545582202921683720022793881949521658844998239149875887307438669330938603404609504445481400696949230377835724872140171956788920320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (28280145595678300448549073480162516509670313295053863960149420729096581363644392964856859349034678095600193111600960645320905627235992008890626375964583526400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-596381585959089289763008162422574000423117345319622557987908039743306870832098662144005613874739461451310321250103058908047923128995562987625171151887866842020431 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 1482694097406698478556889663676744545582202921683720022793881949521658844998239149875887307438669330938603404609504445481400696949230377835724872140171956788920320) * (28280145595678300448549073480162516509670313295053863960149420729096581363644392964856859349034678095600193111600960645320905627235992008890626375964583526400000000000000000000 : Int) = (86636439901209651061301252777874930918757031892032675695629636134156925602497413289920938298356583873127588563596825621147695703383869909423677063625713875000881022687525018669 : Int) * 1482694097406698478556889663676744545582202921683720022793881949521658844998239149875887307438669330938603404609504445481400696949230377835724872140171956788920320 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G021082F02LogY * q11EdgeS004G021082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G021082F02LogY) * q11EdgeS004G021082F02LogP6) / ((1 : Rat) - (q11EdgeS004G021082F02LogY ^ 2))))) + ((q11EdgeS004G021082F02LogK : Rat) * L2.lo)) = N3.frac (86636439901209651061301252777874930918757031892032675695629636134156925602497413289920938298356583873127588563596825621147695703383869909423677063625713875000881022687525018669) (28280145595678300448549073480162516509670313295053863960149420729096581363644392964856859349034678095600193111600960645320905627235992008890626375964583526400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (2750608068612896465059020531146947397740874083613626309123235934667271821843492626469074231841800675750167960952524420346400365763029459435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1283717833252552795287350358161683589248660538254303050037993029888882116881592337554880785661185567912210739921648870546667270085913747043917638216599096786944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1482694097406698478556889663676744545582202921683720022793881949521658844998239149875887307438669330938603404609504445481400696949230377835724872140171956788920320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1106372513990164877762896967081021471406369708263974233214552933627876104103883799752934745181479046005784735412542999473459376665195227128 : Int) * 1283717833252552795287350358161683589248660538254303050037993029888882116881592337554880785661185567912210739921648870546667270085913747043917638216599096786944 + (1978310863422180621774864628726583387080711933795906069416548728714149985205720729635196426600310583791485860286912520005035822555238173686493119725893 : Int) * 2750608068612896465059020531146947397740874083613626309123235934667271821843492626469074231841800675750167960952524420346400365763029459435) * (1482694097406698478556889663676744545582202921683720022793881949521658844998239149875887307438669330938603404609504445481400696949230377835724872140171956788920320 : Int) = (-596381581389191195257770926122636708064709721163177990919365019391079307502412196318790728417435716004592872691770721645280001917362812885024989936088760275207601 : Int) * 2750608068612896465059020531146947397740874083613626309123235934667271821843492626469074231841800675750167960952524420346400365763029459435 * 1283717833252552795287350358161683589248660538254303050037993029888882116881592337554880785661185567912210739921648870546667270085913747043917638216599096786944 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G021082F02LogY * q11EdgeS004G021082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G021082F02LogY) * q11EdgeS004G021082F02LogP6) / ((1 : Rat) - (q11EdgeS004G021082F02LogY ^ 2))))) = N3.frac (-596381581389191195257770926122636708064709721163177990919365019391079307502412196318790728417435716004592872691770721645280001917362812885024989936088760275207601) (1482694097406698478556889663676744545582202921683720022793881949521658844998239149875887307438669330938603404609504445481400696949230377835724872140171956788920320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1482694097406698478556889663676744545582202921683720022793881949521658844998239149875887307438669330938603404609504445481400696949230377835724872140171956788920320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (735384172683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1482694097406698478556889663676744545582202921683720022793881949521658844998239149875887307438669330938603404609504445481400696949230377835724872140171956788920320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-596381581389191195257770926122636708064709721163177990919365019391079307502412196318790728417435716004592872691770721645280001917362812885024989936088760275207601 : Int) * 735384172683 + (1 : Int) * 1482694097406698478556889663676744545582202921683720022793881949521658844998239149875887307438669330938603404609504445481400696949230377835724872140171956788920320) * (1482694097406698478556889663676744545582202921683720022793881949521658844998239149875887307438669330938603404609504445481400696949230377835724872140171956788920320 : Int) = (-596381581387174978221174682598154574749967331668815647073549638996813795434471857098931931316874339103275435977428719015511793295448505205063449735272481467696561 : Int) * 1482694097406698478556889663676744545582202921683720022793881949521658844998239149875887307438669330938603404609504445481400696949230377835724872140171956788920320 * 735384172683 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G021082F02LogY * q11EdgeS004G021082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G021082F02LogY) * q11EdgeS004G021082F02LogP6) / ((1 : Rat) - (q11EdgeS004G021082F02LogY ^ 2))))) + ((q11EdgeS004G021082F02LogUp - q11EdgeS004G021082F02LogDown) / q11EdgeS004G021082F02LogDown)) = N3.frac (-596381581387174978221174682598154574749967331668815647073549638996813795434471857098931931316874339103275435977428719015511793295448505205063449735272481467696561) (1482694097406698478556889663676744545582202921683720022793881949521658844998239149875887307438669330938603404609504445481400696949230377835724872140171956788920320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G021082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1482694097406698478556889663676744545582202921683720022793881949521658844998239149875887307438669330938603404609504445481400696949230377835724872140171956788920320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (28280145595678300448549073480162516509670313295053863960149420729096581363644392964856859349034678095600193111600960645320905627235992008890626375964583526400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-596381581387174978221174682598154574749967331668815647073549638996813795434471857098931931316874339103275435977428719015511793295448505205063449735272481467696561 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 1482694097406698478556889663676744545582202921683720022793881949521658844998239149875887307438669330938603404609504445481400696949230377835724872140171956788920320) * (28280145595678300448549073480162516509670313295053863960149420729096581363644392964856859349034678095600193111600960645320905627235992008890626375964583526400000000000000000000 : Int) = (86636439988411996175994836272279779362092268669704311011377267500026670389934780057664658863825492528244896642550905946221493823054634451239791964240672395194028574428187780051 : Int) * 1482694097406698478556889663676744545582202921683720022793881949521658844998239149875887307438669330938603404609504445481400696949230377835724872140171956788920320 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G021082F02LogY * q11EdgeS004G021082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G021082F02LogY) * q11EdgeS004G021082F02LogP6) / ((1 : Rat) - (q11EdgeS004G021082F02LogY ^ 2))))) + ((q11EdgeS004G021082F02LogUp - q11EdgeS004G021082F02LogDown) / q11EdgeS004G021082F02LogDown)) + ((q11EdgeS004G021082F02LogK : Rat) * L2.hi)) = N3.frac (86636439988411996175994836272279779362092268669704311011377267500026670389934780057664658863825492528244896642550905946221493823054634451239791964240672395194028574428187780051) (28280145595678300448549073480162516509670313295053863960149420729096581363644392964856859349034678095600193111600960645320905627235992008890626375964583526400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (28280145595678300448549073480162516509670313295053863960149420729096581363644392964856859349034678095600193111600960645320905627235992008890626375964583526400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3368362186758 : Int) * 28280145595678300448549073480162516509670313295053863960149420729096581363644392964856859349034678095600193111600960645320905627235992008890626375964583526400000000000000000000 ≤ (86636439901209651061301252777874930918757031892032675695629636134156925602497413289920938298356583873127588563596825621147695703383869909423677063625713875000881022687525018669 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3037456688616986594267608888721202092598665276105779606733662798363329839664481400822393558716117814647298527900672929546429102409212870047364566800263278068219485476978950144 rfl
  have hInt115 : (86636439901209651061301252777874930918757031892032675695629636134156925602497413289920938298356583873127588563596825621147695703383869909423677063625713875000881022687525018669 : Int) * 1099511627776 < ((3368362186758 : Int)+1) * 28280145595678300448549073480162516509670313295053863960149420729096581363644392964856859349034678095600193111600960645320905627235992008890626375964583526400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25242688907061313854281464591441314417071648018948084353415757930733251523979911564034465790318560280952894583700287715774476524826779138843261809164320248331780514523021049855 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G021082F02LogY * q11EdgeS004G021082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G021082F02LogY) * q11EdgeS004G021082F02LogP6) / ((1 : Rat) - (q11EdgeS004G021082F02LogY ^ 2))))) + ((q11EdgeS004G021082F02LogK : Rat) * L2.lo))) = N3.frac (3368362186758) 1099511627776 := root129_rdn_cert (3368362186758 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (28280145595678300448549073480162516509670313295053863960149420729096581363644392964856859349034678095600193111600960645320905627235992008890626375964583526400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3368362190149 : Int)-1) * 28280145595678300448549073480162516509670313295053863960149420729096581363644392964856859349034678095600193111600960645320905627235992008890626375964583526400000000000000000000 < (86636439988411996175994836272279779362092268669704311011377267500026670389934780057664658863825492528244896642550905946221493823054634451239791964240672395194028574428187780051 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13336310280441869408549611415896122186357352285032844204034692385902757534198260277276132437443771852069035979591083177686719343055616374225455999149939317393514461666870296575 rfl
  have hInt119 : (86636439988411996175994836272279779362092268669704311011377267500026670389934780057664658863825492528244896642550905946221493823054634451239791964240672395194028574428187780051 : Int) * 1099511627776 ≤ (3368362190149 : Int) * 28280145595678300448549073480162516509670313295053863960149420729096581363644392964856859349034678095600193111600960645320905627235992008890626375964583526400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14943835315236431039999462064266394323312961010021019756114728343193823829446132687580726911590906243531157132009877467634186284180375634665170376814644209006485538333129703424 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G021082F02LogY * q11EdgeS004G021082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G021082F02LogY) * q11EdgeS004G021082F02LogP6) / ((1 : Rat) - (q11EdgeS004G021082F02LogY ^ 2))))) + ((q11EdgeS004G021082F02LogUp - q11EdgeS004G021082F02LogDown) / q11EdgeS004G021082F02LogDown)) + ((q11EdgeS004G021082F02LogK : Rat) * L2.hi))) = N3.frac (3368362190149) 1099511627776 := root129_rup_cert (3368362190149 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G021082F02LogPositive.lo = N3.frac (1684181093379) (549755813888) := rfl
  have hBridge122 : q11EdgeS004G021082F02LogPositive.hi = N3.frac (3368362190149) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3368362186758 : Int) * 549755813888 = (1684181093379 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G021082F02LogY * q11EdgeS004G021082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G021082F02LogY) * q11EdgeS004G021082F02LogP6) / ((1 : Rat) - (q11EdgeS004G021082F02LogY ^ 2))))) + ((q11EdgeS004G021082F02LogK : Rat) * L2.lo))) = q11EdgeS004G021082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3368362190149 : Int) * 1099511627776 = (3368362190149 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G021082F02LogY * q11EdgeS004G021082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G021082F02LogY) * q11EdgeS004G021082F02LogP6) / ((1 : Rat) - (q11EdgeS004G021082F02LogY ^ 2))))) + ((q11EdgeS004G021082F02LogUp - q11EdgeS004G021082F02LogDown) / q11EdgeS004G021082F02LogDown)) + ((q11EdgeS004G021082F02LogK : Rat) * L2.hi))) = q11EdgeS004G021082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G021082F02LogValue : QI := ⟨((1684181093379 : Rat) / 549755813888), ((3368362190149 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G021082F02LogValue_exact : logI q11EdgeS004G021082F02LogArgument = q11EdgeS004G021082F02LogValue := by
  refine q11LogI082_exact q11EdgeS004G021082F02LogArgument q11EdgeS004G021082F02LogK q11EdgeS004G021082F02LogPositive q11EdgeS004G021082F02LogValue q11EdgeS004G021082F02LogK_exact q11EdgeS004G021082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G021082F02LogArgument = N3.frac (44773760747925555534651859697293774274214521) (2091987782978873614109490186272388025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2091987782978873614109490186272388025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2091987782978873614109490186272388024999999 rfl
  have hInt7 : (0 : Int) * 2091987782978873614109490186272388025000000 < (44773760747925555534651859697293774274214521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44773760747925555534651859697293774274214520 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G021082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G021082F02LogPositive.lo = N3.frac (1684181093379) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G021082F02LogPositive.hi = N3.frac (3368362190149) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G021082F02LogValue.lo = N3.frac (1684181093379) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G021082F02LogValue.hi = N3.frac (3368362190149) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1684181093379 : Int) * 549755813888 = (1684181093379 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G021082F02LogPositive.lo = q11EdgeS004G021082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3368362190149 : Int) * 1099511627776 = (3368362190149 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G021082F02LogPositive.hi = q11EdgeS004G021082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G021082F02AtanMagnitude : Rat := ((6594431530632774764789 : Rat) / 1134563147525000000000)
def q11EdgeS004G021082F02AtanReduced : Rat := ((1134563147525000000000 : Rat) / 6594431530632774764789)
def q11EdgeS004G021082F02AtanRatio : Rat := ((-120951702384280868517 : Rat) / 1618369957062123474068)
def q11EdgeS004G021082F02AtanDown : Rat := ((-41086959935 : Rat) / 549755813888)
def q11EdgeS004G021082F02AtanUp : Rat := ((-82173919869 : Rat) / 1099511627776)
def q11EdgeS004G021082F02AtanIndex : Nat := 1
theorem q11EdgeS004G021082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G021082F02AtanArgument = q11EdgeS004G021082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS004G021082F02AtanArgument = N3.frac (6594431530632774764789) (1134563147525000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1134563147525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1134563147524999999999 rfl
  have hInt5 : (0 : Int) * 1134563147525000000000 ≤ (6594431530632774764789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6594431530632774764789 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G021082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G021082F02AtanMagnitude = N3.frac (6594431530632774764789) (1134563147525000000000) := rfl
  have hInt8 : (1134563147525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1134563147525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6594431530632774764789 : Int) * 1134563147525000000000 = (6594431530632774764789 : Int) * 1134563147525000000000 := rfl
  have hBridge11 : q11EdgeS004G021082F02AtanArgument = q11EdgeS004G021082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G021082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS004G021082F02AtanMagnitude = q11EdgeS004G021082F02AtanReduced := by
  have hBridge1 : q11EdgeS004G021082F02AtanMagnitude = N3.frac (6594431530632774764789) (1134563147525000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1134563147525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1134563147524999999999 rfl
  have hInt5 : (1 : Int) * 1134563147525000000000 < (6594431530632774764789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5459868383107774764788 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G021082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1134563147525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6594431530632774764789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6594431530632774764789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1134563147525000000000 * (6594431530632774764789 : Int) = (1134563147525000000000 : Int) * 1 * (6594431530632774764789 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G021082F02AtanMagnitude) = N3.frac (1134563147525000000000) (6594431530632774764789) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G021082F02AtanReduced = N3.frac (1134563147525000000000) (6594431530632774764789) := rfl
  have hInt14 : (6594431530632774764789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (6594431530632774764789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1134563147525000000000 : Int) * 6594431530632774764789 = (1134563147525000000000 : Int) * 6594431530632774764789 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G021082F02AtanMagnitude) = q11EdgeS004G021082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G021082F02AtanIndex_exact : atIdx q11EdgeS004G021082F02AtanReduced = q11EdgeS004G021082F02AtanIndex := by
  have hBridge1 : q11EdgeS004G021082F02AtanReduced = N3.frac (1134563147525000000000) (6594431530632774764789) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (6594431530632774764789 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6594431530632774764788 rfl
  have hInt12 : (1 : Int) * 6594431530632774764789 ≤ (1134563147525000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2482073649567225235211 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G021082F02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (6594431530632774764789 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6594431530632774764788 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (1134563147525000000000 : Int) * 8 < (3 : Int) * 6594431530632774764789 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10706789411698324294366 rfl
  have hBridge25 : q11EdgeS004G021082F02AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G021082F02AtanIndex]
theorem q11EdgeS004G021082F02AtanRatio_exact : (q11EdgeS004G021082F02AtanReduced - (q11EdgeS004G021082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS004G021082F02AtanReduced * ((q11EdgeS004G021082F02AtanIndex : Rat) / 4)) = q11EdgeS004G021082F02AtanRatio := by
  have hBridge1 : q11EdgeS004G021082F02AtanReduced = N3.frac (1134563147525000000000) (6594431530632774764789) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G021082F02AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G021082F02AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G021082F02AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G021082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (6594431530632774764789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26377726122531099059156 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1134563147525000000000 : Int) * 4 - (1 : Int) * 6594431530632774764789) * (26377726122531099059156 : Int) = (-2056178940532774764789 : Int) * 6594431530632774764789 * 4 := rfl
  have hBridge16 : (q11EdgeS004G021082F02AtanReduced - ((q11EdgeS004G021082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (-2056178940532774764789) (26377726122531099059156) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (6594431530632774764789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6594431530632774764789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1134563147525000000000 : Int) * (1 : Int) * (6594431530632774764789 : Int) = (283640786881250000000 : Int) * 6594431530632774764789 * 4 := rfl
  have hBridge22 : (q11EdgeS004G021082F02AtanReduced * ((q11EdgeS004G021082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (283640786881250000000) (6594431530632774764789) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6594431530632774764789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6594431530632774764789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 6594431530632774764789 + (283640786881250000000 : Int) * 1) * (6594431530632774764789 : Int) = (6878072317514024764789 : Int) * 1 * 6594431530632774764789 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G021082F02AtanReduced * ((q11EdgeS004G021082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (6878072317514024764789) (6594431530632774764789) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (26377726122531099059156 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (6594431530632774764789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1618369957062123474068 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6878072317514024764789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-2056178940532774764789 : Int) * 6594431530632774764789 * (1618369957062123474068 : Int) = (-120951702384280868517 : Int) * 26377726122531099059156 * (6878072317514024764789 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G021082F02AtanReduced - ((q11EdgeS004G021082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G021082F02AtanReduced * ((q11EdgeS004G021082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-120951702384280868517) (1618369957062123474068) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G021082F02AtanRatio = N3.frac (-120951702384280868517) (1618369957062123474068) := rfl
  have hInt35 : (1618369957062123474068 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1618369957062123474068 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-120951702384280868517 : Int) * 1618369957062123474068 = (-120951702384280868517 : Int) * 1618369957062123474068 := rfl
  have hBridge38 : ((q11EdgeS004G021082F02AtanReduced - ((q11EdgeS004G021082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G021082F02AtanReduced * ((q11EdgeS004G021082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G021082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G021082F02AtanDown_exact : rdn q11EdgeS004G021082F02AtanRatio = q11EdgeS004G021082F02AtanDown := by
  have hBridge1 : q11EdgeS004G021082F02AtanRatio = N3.frac (-120951702384280868517) (1618369957062123474068) := rfl
  have hInt2 : 0 < (1618369957062123474068 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-82173919870 : Int) * 1618369957062123474068 ≤ (-120951702384280868517 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 819316951808153802968 rfl
  have hInt4 : (-120951702384280868517 : Int) * 1099511627776 < ((-82173919870 : Int)+1) * 1618369957062123474068 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 799053005253969671099 rfl
  have hBridge5 : (rdn q11EdgeS004G021082F02AtanRatio) = N3.frac (-82173919870) 1099511627776 := root129_rdn_cert (-82173919870 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G021082F02AtanDown = N3.frac (-41086959935) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-82173919870 : Int) * 549755813888 = (-41086959935 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G021082F02AtanRatio) = q11EdgeS004G021082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G021082F02AtanUp_exact : rup q11EdgeS004G021082F02AtanRatio = q11EdgeS004G021082F02AtanUp := by
  have hBridge1 : q11EdgeS004G021082F02AtanRatio = N3.frac (-120951702384280868517) (1618369957062123474068) := rfl
  have hInt2 : 0 < (1618369957062123474068 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-82173919869 : Int)-1) * 1618369957062123474068 < (-120951702384280868517 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 819316951808153802967 rfl
  have hInt4 : (-120951702384280868517 : Int) * 1099511627776 ≤ (-82173919869 : Int) * 1618369957062123474068 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 799053005253969671100 rfl
  have hBridge5 : (rup q11EdgeS004G021082F02AtanRatio) = N3.frac (-82173919869) 1099511627776 := root129_rup_cert (-82173919869 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G021082F02AtanUp = N3.frac (-82173919869) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-82173919869 : Int) * 1099511627776 = (-82173919869 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G021082F02AtanRatio) = q11EdgeS004G021082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G021082F02AtanH0 : Rat := ((249187847328536940701787892147178789822334092394748245983457487354698198989593960785097006718691319809519932004633157751 : Rat) / (99 * 2 ^ 390))
def q11EdgeS004G021082F02AtanH1 : Rat := ((274422977200655861646572908992804050713122727140433943678083225784004860959274392389830797387273 : Rat) / (99 * 2 ^ 312))
def q11EdgeS004G021082F02AtanH2 : Rat := ((2722234491123759433016929608839413502585683347774630728130007548392907091 : Rat) / (495 * 2 ^ 234))
def q11EdgeS004G021082F02AtanH3 : Rat := ((9003934865534643635222578468959029293810867922239 : Rat) / (693 * 2 ^ 156))
def q11EdgeS004G021082F02AtanH4 : Rat := ((3309352759449927573603959 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G021082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G021082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G021082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G021082F02AtanP1 : Rat := ((1688138276700295204225 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G021082F02AtanP2 : Rat := ((2849810841260642453993332205260534457850625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G021082F02AtanP3 : Rat := ((4810874762487559484019953808257762513985744350515653088918890625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G021082F02AtanP4 : Rat := ((8121421830966690663098018209355482950106256647629430575224609987483769094694812890625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G021082F02AtanP5 : Rat := ((13710083054084265349141777346044599391653136852110852902623277363840609013931102951364311419788396962890625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G021082F02AtanP6 : Rat := ((23144515980339731877528390411563917331163756462450526412134898682245212499317291038853918139533867441835030821475359980712890625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G021082F02AtanH6_exact : hsum (-q11EdgeS004G021082F02AtanDown ^ 2) 6 0 = q11EdgeS004G021082F02AtanH6 := by
  have hBridge1 : q11EdgeS004G021082F02AtanDown = N3.frac (-41086959935) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-41086959935 : Int) * (-41086959935 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1688138276700295204225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G021082F02AtanDown * q11EdgeS004G021082F02AtanDown) = N3.frac (1688138276700295204225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082F02AtanDown ^ 2) = (q11EdgeS004G021082F02AtanDown * q11EdgeS004G021082F02AtanDown) := pow_two q11EdgeS004G021082F02AtanDown
  have hBridge8 : (q11EdgeS004G021082F02AtanDown ^ 2) = N3.frac (1688138276700295204225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G021082F02AtanDown ^ 2)) = N3.frac (-1688138276700295204225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1688138276700295204225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G021082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G021082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G021082F02AtanH5_exact : hsum (-q11EdgeS004G021082F02AtanDown ^ 2) 5 1 = q11EdgeS004G021082F02AtanH5 := by
  have hBridge1 : q11EdgeS004G021082F02AtanDown = N3.frac (-41086959935) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-41086959935 : Int) * (-41086959935 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1688138276700295204225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G021082F02AtanDown * q11EdgeS004G021082F02AtanDown) = N3.frac (1688138276700295204225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082F02AtanDown ^ 2) = (q11EdgeS004G021082F02AtanDown * q11EdgeS004G021082F02AtanDown) := pow_two q11EdgeS004G021082F02AtanDown
  have hBridge8 : (q11EdgeS004G021082F02AtanDown ^ 2) = N3.frac (1688138276700295204225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G021082F02AtanDown ^ 2)) = N3.frac (-1688138276700295204225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1688138276700295204225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G021082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G021082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1688138276700295204225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G021082F02AtanDown ^ 2)) * q11EdgeS004G021082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G021082F02AtanDown ^ 2)) * q11EdgeS004G021082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G021082F02AtanDown ^ 2)) * q11EdgeS004G021082F02AtanH6)) = q11EdgeS004G021082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G021082F02AtanDown ^ 2) 5 0 q11EdgeS004G021082F02AtanH6 q11EdgeS004G021082F02AtanH5 q11EdgeS004G021082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f927ad55c22eba87 : q11EdgeS004G021082F02AtanH4 = N3.frac (3309352759449927573603959) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G021082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082F02AtanH4_exact : hsum (-q11EdgeS004G021082F02AtanDown ^ 2) 4 2 = q11EdgeS004G021082F02AtanH4 := by
  have hBridge1 : q11EdgeS004G021082F02AtanDown = N3.frac (-41086959935) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-41086959935 : Int) * (-41086959935 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1688138276700295204225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G021082F02AtanDown * q11EdgeS004G021082F02AtanDown) = N3.frac (1688138276700295204225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082F02AtanDown ^ 2) = (q11EdgeS004G021082F02AtanDown * q11EdgeS004G021082F02AtanDown) := pow_two q11EdgeS004G021082F02AtanDown
  have hBridge8 : (q11EdgeS004G021082F02AtanDown ^ 2) = N3.frac (1688138276700295204225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G021082F02AtanDown ^ 2)) = N3.frac (-1688138276700295204225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1688138276700295204225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G021082F02AtanH4 = N3.frac (3309352759449927573603959) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f927ad55c22eba87
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G021082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1688138276700295204225 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1688138276700295204225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G021082F02AtanDown ^ 2)) * q11EdgeS004G021082F02AtanH5) = N3.frac (-1688138276700295204225) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1688138276700295204225 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3309352759449927573603959 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G021082F02AtanDown ^ 2)) * q11EdgeS004G021082F02AtanH5)) = N3.frac (3309352759449927573603959) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3309352759449927573603959 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3309352759449927573603959 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G021082F02AtanDown ^ 2)) * q11EdgeS004G021082F02AtanH5)) = q11EdgeS004G021082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G021082F02AtanDown ^ 2) 4 1 q11EdgeS004G021082F02AtanH5 q11EdgeS004G021082F02AtanH4 q11EdgeS004G021082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1911b892afbf01e5 : q11EdgeS004G021082F02AtanH3 = N3.frac (9003934865534643635222578468959029293810867922239) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G021082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082F02AtanH3_exact : hsum (-q11EdgeS004G021082F02AtanDown ^ 2) 3 3 = q11EdgeS004G021082F02AtanH3 := by
  have hBridge1 : q11EdgeS004G021082F02AtanDown = N3.frac (-41086959935) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-41086959935 : Int) * (-41086959935 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1688138276700295204225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G021082F02AtanDown * q11EdgeS004G021082F02AtanDown) = N3.frac (1688138276700295204225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082F02AtanDown ^ 2) = (q11EdgeS004G021082F02AtanDown * q11EdgeS004G021082F02AtanDown) := pow_two q11EdgeS004G021082F02AtanDown
  have hBridge8 : (q11EdgeS004G021082F02AtanDown ^ 2) = N3.frac (1688138276700295204225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G021082F02AtanDown ^ 2)) = N3.frac (-1688138276700295204225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1688138276700295204225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G021082F02AtanH3 = N3.frac (9003934865534643635222578468959029293810867922239) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_1911b892afbf01e5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G021082F02AtanH4 = N3.frac (3309352759449927573603959) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f927ad55c22eba87
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1688138276700295204225 : Int) * (3309352759449927573603959 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-5586645064331167308960204781853127187173526775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G021082F02AtanDown ^ 2)) * q11EdgeS004G021082F02AtanH4) = N3.frac (-5586645064331167308960204781853127187173526775) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-5586645064331167308960204781853127187173526775 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9003934865534643635222578468959029293810867922239 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G021082F02AtanDown ^ 2)) * q11EdgeS004G021082F02AtanH4)) = N3.frac (9003934865534643635222578468959029293810867922239) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9003934865534643635222578468959029293810867922239 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9003934865534643635222578468959029293810867922239 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G021082F02AtanDown ^ 2)) * q11EdgeS004G021082F02AtanH4)) = q11EdgeS004G021082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G021082F02AtanDown ^ 2) 3 2 q11EdgeS004G021082F02AtanH4 q11EdgeS004G021082F02AtanH3 q11EdgeS004G021082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_13740941c9d0baf3 : q11EdgeS004G021082F02AtanH2 = N3.frac (2722234491123759433016929608839413502585683347774630728130007548392907091) (((495 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G021082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082F02AtanH2_exact : hsum (-q11EdgeS004G021082F02AtanDown ^ 2) 2 4 = q11EdgeS004G021082F02AtanH2 := by
  have hBridge1 : q11EdgeS004G021082F02AtanDown = N3.frac (-41086959935) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-41086959935 : Int) * (-41086959935 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1688138276700295204225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G021082F02AtanDown * q11EdgeS004G021082F02AtanDown) = N3.frac (1688138276700295204225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082F02AtanDown ^ 2) = (q11EdgeS004G021082F02AtanDown * q11EdgeS004G021082F02AtanDown) := pow_two q11EdgeS004G021082F02AtanDown
  have hBridge8 : (q11EdgeS004G021082F02AtanDown ^ 2) = N3.frac (1688138276700295204225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G021082F02AtanDown ^ 2)) = N3.frac (-1688138276700295204225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1688138276700295204225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G021082F02AtanH2 = N3.frac (2722234491123759433016929608839413502585683347774630728130007548392907091) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_13740941c9d0baf3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G021082F02AtanH3 = N3.frac (9003934865534643635222578468959029293810867922239) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_1911b892afbf01e5
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1688138276700295204225 : Int) * (9003934865534643635222578468959029293810867922239 : Int) * (((99 * 2 ^ 234 : Nat) : Int) : Int) = (-2171412441060765361446742524457715316991161040968469542870408846322825 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G021082F02AtanDown ^ 2)) * q11EdgeS004G021082F02AtanH3) = N3.frac (-2171412441060765361446742524457715316991161040968469542870408846322825) (((99 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 234 : Nat) : Int) + (-2171412441060765361446742524457715316991161040968469542870408846322825 : Int) * 5) * (((495 * 2 ^ 234 : Nat) : Int) : Int) = (2722234491123759433016929608839413502585683347774630728130007548392907091 : Int) * 5 * ((99 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G021082F02AtanDown ^ 2)) * q11EdgeS004G021082F02AtanH3)) = N3.frac (2722234491123759433016929608839413502585683347774630728130007548392907091) (((495 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (2722234491123759433016929608839413502585683347774630728130007548392907091 : Int) * ((495 * 2 ^ 234 : Nat) : Int) = (2722234491123759433016929608839413502585683347774630728130007548392907091 : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G021082F02AtanDown ^ 2)) * q11EdgeS004G021082F02AtanH3)) = q11EdgeS004G021082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G021082F02AtanDown ^ 2) 2 3 q11EdgeS004G021082F02AtanH3 q11EdgeS004G021082F02AtanH2 q11EdgeS004G021082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_dc7164bcccaddfe1 : q11EdgeS004G021082F02AtanH1 = N3.frac (274422977200655861646572908992804050713122727140433943678083225784004860959274392389830797387273) (((99 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G021082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082F02AtanH1_exact : hsum (-q11EdgeS004G021082F02AtanDown ^ 2) 1 5 = q11EdgeS004G021082F02AtanH1 := by
  have hBridge1 : q11EdgeS004G021082F02AtanDown = N3.frac (-41086959935) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-41086959935 : Int) * (-41086959935 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1688138276700295204225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G021082F02AtanDown * q11EdgeS004G021082F02AtanDown) = N3.frac (1688138276700295204225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082F02AtanDown ^ 2) = (q11EdgeS004G021082F02AtanDown * q11EdgeS004G021082F02AtanDown) := pow_two q11EdgeS004G021082F02AtanDown
  have hBridge8 : (q11EdgeS004G021082F02AtanDown ^ 2) = N3.frac (1688138276700295204225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G021082F02AtanDown ^ 2)) = N3.frac (-1688138276700295204225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1688138276700295204225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G021082F02AtanH1 = N3.frac (274422977200655861646572908992804050713122727140433943678083225784004860959274392389830797387273) (((99 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_dc7164bcccaddfe1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G021082F02AtanH2 = N3.frac (2722234491123759433016929608839413502585683347774630728130007548392907091) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_13740941c9d0baf3
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((99 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1688138276700295204225 : Int) * (2722234491123759433016929608839413502585683347774630728130007548392907091 : Int) * (((99 * 2 ^ 312 : Nat) : Int) : Int) = (-919101648523953662160357818114776559882152694603327447902606474328150567136303511566659131895 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G021082F02AtanDown ^ 2)) * q11EdgeS004G021082F02AtanH2) = N3.frac (-919101648523953662160357818114776559882152694603327447902606474328150567136303511566659131895) (((99 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((99 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 312 : Nat) : Int) + (-919101648523953662160357818114776559882152694603327447902606474328150567136303511566659131895 : Int) * 3) * (((99 * 2 ^ 312 : Nat) : Int) : Int) = (274422977200655861646572908992804050713122727140433943678083225784004860959274392389830797387273 : Int) * 3 * ((99 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G021082F02AtanDown ^ 2)) * q11EdgeS004G021082F02AtanH2)) = N3.frac (274422977200655861646572908992804050713122727140433943678083225784004860959274392389830797387273) (((99 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (274422977200655861646572908992804050713122727140433943678083225784004860959274392389830797387273 : Int) * ((99 * 2 ^ 312 : Nat) : Int) = (274422977200655861646572908992804050713122727140433943678083225784004860959274392389830797387273 : Int) * ((99 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G021082F02AtanDown ^ 2)) * q11EdgeS004G021082F02AtanH2)) = q11EdgeS004G021082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G021082F02AtanDown ^ 2) 1 4 q11EdgeS004G021082F02AtanH2 q11EdgeS004G021082F02AtanH1 q11EdgeS004G021082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_85149146913159d0 : q11EdgeS004G021082F02AtanH0 = N3.frac (249187847328536940701787892147178789822334092394748245983457487354698198989593960785097006718691319809519932004633157751) (((99 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G021082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082F02AtanH0_exact : hsum (-q11EdgeS004G021082F02AtanDown ^ 2) 0 6 = q11EdgeS004G021082F02AtanH0 := by
  have hBridge1 : q11EdgeS004G021082F02AtanDown = N3.frac (-41086959935) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-41086959935 : Int) * (-41086959935 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1688138276700295204225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G021082F02AtanDown * q11EdgeS004G021082F02AtanDown) = N3.frac (1688138276700295204225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082F02AtanDown ^ 2) = (q11EdgeS004G021082F02AtanDown * q11EdgeS004G021082F02AtanDown) := pow_two q11EdgeS004G021082F02AtanDown
  have hBridge8 : (q11EdgeS004G021082F02AtanDown ^ 2) = N3.frac (1688138276700295204225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G021082F02AtanDown ^ 2)) = N3.frac (-1688138276700295204225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1688138276700295204225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G021082F02AtanH0 = N3.frac (249187847328536940701787892147178789822334092394748245983457487354698198989593960785097006718691319809519932004633157751) (((99 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_85149146913159d0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G021082F02AtanH1 = N3.frac (274422977200655861646572908992804050713122727140433943678083225784004860959274392389830797387273) (((99 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_dc7164bcccaddfe1
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1688138276700295204225 : Int) * (274422977200655861646572908992804050713122727140433943678083225784004860959274392389830797387273 : Int) * (((99 * 2 ^ 390 : Nat) : Int) : Int) = (-463263931818479587212105927331147246651135622920824104662899654602694154612365648823784272259505690630862941950828425 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G021082F02AtanDown ^ 2)) * q11EdgeS004G021082F02AtanH1) = N3.frac (-463263931818479587212105927331147246651135622920824104662899654602694154612365648823784272259505690630862941950828425) (((99 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((99 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 390 : Nat) : Int) + (-463263931818479587212105927331147246651135622920824104662899654602694154612365648823784272259505690630862941950828425 : Int) * 1) * (((99 * 2 ^ 390 : Nat) : Int) : Int) = (249187847328536940701787892147178789822334092394748245983457487354698198989593960785097006718691319809519932004633157751 : Int) * 1 * ((99 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G021082F02AtanDown ^ 2)) * q11EdgeS004G021082F02AtanH1)) = N3.frac (249187847328536940701787892147178789822334092394748245983457487354698198989593960785097006718691319809519932004633157751) (((99 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (249187847328536940701787892147178789822334092394748245983457487354698198989593960785097006718691319809519932004633157751 : Int) * ((99 * 2 ^ 390 : Nat) : Int) = (249187847328536940701787892147178789822334092394748245983457487354698198989593960785097006718691319809519932004633157751 : Int) * ((99 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G021082F02AtanDown ^ 2)) * q11EdgeS004G021082F02AtanH1)) = q11EdgeS004G021082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G021082F02AtanDown ^ 2) 0 5 q11EdgeS004G021082F02AtanH1 q11EdgeS004G021082F02AtanH0 q11EdgeS004G021082F02AtanH1_exact hBridge33
theorem q11EdgeS004G021082F02AtanP0_exact : (q11EdgeS004G021082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G021082F02AtanP0 := by
  have hBridge1 : q11EdgeS004G021082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G021082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_eef9fa2e47d60e56 : q11EdgeS004G021082F02AtanP1 = N3.frac (1688138276700295204225) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G021082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082F02AtanP1_exact : (q11EdgeS004G021082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G021082F02AtanP1 := by
  have hBridge1 : q11EdgeS004G021082F02AtanP1 = N3.frac (1688138276700295204225) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_eef9fa2e47d60e56
  have hBridge2 : q11EdgeS004G021082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G021082F02AtanDown = N3.frac (-41086959935) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-41086959935 : Int) * (-41086959935 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1688138276700295204225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G021082F02AtanDown * q11EdgeS004G021082F02AtanDown) = N3.frac (1688138276700295204225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082F02AtanDown ^ 2) = (q11EdgeS004G021082F02AtanDown * q11EdgeS004G021082F02AtanDown) := pow_two q11EdgeS004G021082F02AtanDown
  have hBridge10 : (q11EdgeS004G021082F02AtanDown ^ 2) = N3.frac (1688138276700295204225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1688138276700295204225 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1688138276700295204225 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G021082F02AtanP0 * (q11EdgeS004G021082F02AtanDown ^ 2)) = N3.frac (1688138276700295204225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1688138276700295204225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1688138276700295204225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G021082F02AtanP0 * (q11EdgeS004G021082F02AtanDown ^ 2)) = q11EdgeS004G021082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082F02AtanDown ^ 2) 0 q11EdgeS004G021082F02AtanP0 q11EdgeS004G021082F02AtanP1 q11EdgeS004G021082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ab7f68329bf48ab1 : q11EdgeS004G021082F02AtanP2 = N3.frac (2849810841260642453993332205260534457850625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G021082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082F02AtanP2_exact : (q11EdgeS004G021082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G021082F02AtanP2 := by
  have hBridge1 : q11EdgeS004G021082F02AtanP2 = N3.frac (2849810841260642453993332205260534457850625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ab7f68329bf48ab1
  have hBridge2 : q11EdgeS004G021082F02AtanP1 = N3.frac (1688138276700295204225) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_eef9fa2e47d60e56
  have hBridge3 : q11EdgeS004G021082F02AtanDown = N3.frac (-41086959935) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-41086959935 : Int) * (-41086959935 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1688138276700295204225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G021082F02AtanDown * q11EdgeS004G021082F02AtanDown) = N3.frac (1688138276700295204225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082F02AtanDown ^ 2) = (q11EdgeS004G021082F02AtanDown * q11EdgeS004G021082F02AtanDown) := pow_two q11EdgeS004G021082F02AtanDown
  have hBridge10 : (q11EdgeS004G021082F02AtanDown ^ 2) = N3.frac (1688138276700295204225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1688138276700295204225 : Int) * (1688138276700295204225 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (2849810841260642453993332205260534457850625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G021082F02AtanP1 * (q11EdgeS004G021082F02AtanDown ^ 2)) = N3.frac (2849810841260642453993332205260534457850625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2849810841260642453993332205260534457850625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (2849810841260642453993332205260534457850625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G021082F02AtanP1 * (q11EdgeS004G021082F02AtanDown ^ 2)) = q11EdgeS004G021082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082F02AtanDown ^ 2) 1 q11EdgeS004G021082F02AtanP1 q11EdgeS004G021082F02AtanP2 q11EdgeS004G021082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a6b252f75aa7994b : q11EdgeS004G021082F02AtanP3 = N3.frac (4810874762487559484019953808257762513985744350515653088918890625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G021082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082F02AtanP3_exact : (q11EdgeS004G021082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G021082F02AtanP3 := by
  have hBridge1 : q11EdgeS004G021082F02AtanP3 = N3.frac (4810874762487559484019953808257762513985744350515653088918890625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a6b252f75aa7994b
  have hBridge2 : q11EdgeS004G021082F02AtanP2 = N3.frac (2849810841260642453993332205260534457850625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ab7f68329bf48ab1
  have hBridge3 : q11EdgeS004G021082F02AtanDown = N3.frac (-41086959935) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-41086959935 : Int) * (-41086959935 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1688138276700295204225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G021082F02AtanDown * q11EdgeS004G021082F02AtanDown) = N3.frac (1688138276700295204225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082F02AtanDown ^ 2) = (q11EdgeS004G021082F02AtanDown * q11EdgeS004G021082F02AtanDown) := pow_two q11EdgeS004G021082F02AtanDown
  have hBridge10 : (q11EdgeS004G021082F02AtanDown ^ 2) = N3.frac (1688138276700295204225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2849810841260642453993332205260534457850625 : Int) * (1688138276700295204225 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (4810874762487559484019953808257762513985744350515653088918890625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G021082F02AtanP2 * (q11EdgeS004G021082F02AtanDown ^ 2)) = N3.frac (4810874762487559484019953808257762513985744350515653088918890625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4810874762487559484019953808257762513985744350515653088918890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (4810874762487559484019953808257762513985744350515653088918890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G021082F02AtanP2 * (q11EdgeS004G021082F02AtanDown ^ 2)) = q11EdgeS004G021082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082F02AtanDown ^ 2) 2 q11EdgeS004G021082F02AtanP2 q11EdgeS004G021082F02AtanP3 q11EdgeS004G021082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_90cea9fd85c3476f : q11EdgeS004G021082F02AtanP4 = N3.frac (8121421830966690663098018209355482950106256647629430575224609987483769094694812890625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G021082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082F02AtanP4_exact : (q11EdgeS004G021082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G021082F02AtanP4 := by
  have hBridge1 : q11EdgeS004G021082F02AtanP4 = N3.frac (8121421830966690663098018209355482950106256647629430575224609987483769094694812890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_90cea9fd85c3476f
  have hBridge2 : q11EdgeS004G021082F02AtanP3 = N3.frac (4810874762487559484019953808257762513985744350515653088918890625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a6b252f75aa7994b
  have hBridge3 : q11EdgeS004G021082F02AtanDown = N3.frac (-41086959935) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-41086959935 : Int) * (-41086959935 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1688138276700295204225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G021082F02AtanDown * q11EdgeS004G021082F02AtanDown) = N3.frac (1688138276700295204225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082F02AtanDown ^ 2) = (q11EdgeS004G021082F02AtanDown * q11EdgeS004G021082F02AtanDown) := pow_two q11EdgeS004G021082F02AtanDown
  have hBridge10 : (q11EdgeS004G021082F02AtanDown ^ 2) = N3.frac (1688138276700295204225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4810874762487559484019953808257762513985744350515653088918890625 : Int) * (1688138276700295204225 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (8121421830966690663098018209355482950106256647629430575224609987483769094694812890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G021082F02AtanP3 * (q11EdgeS004G021082F02AtanDown ^ 2)) = N3.frac (8121421830966690663098018209355482950106256647629430575224609987483769094694812890625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8121421830966690663098018209355482950106256647629430575224609987483769094694812890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (8121421830966690663098018209355482950106256647629430575224609987483769094694812890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G021082F02AtanP3 * (q11EdgeS004G021082F02AtanDown ^ 2)) = q11EdgeS004G021082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082F02AtanDown ^ 2) 3 q11EdgeS004G021082F02AtanP3 q11EdgeS004G021082F02AtanP4 q11EdgeS004G021082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e0de56853a2e3b83 : q11EdgeS004G021082F02AtanP5 = N3.frac (13710083054084265349141777346044599391653136852110852902623277363840609013931102951364311419788396962890625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G021082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082F02AtanP5_exact : (q11EdgeS004G021082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G021082F02AtanP5 := by
  have hBridge1 : q11EdgeS004G021082F02AtanP5 = N3.frac (13710083054084265349141777346044599391653136852110852902623277363840609013931102951364311419788396962890625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e0de56853a2e3b83
  have hBridge2 : q11EdgeS004G021082F02AtanP4 = N3.frac (8121421830966690663098018209355482950106256647629430575224609987483769094694812890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_90cea9fd85c3476f
  have hBridge3 : q11EdgeS004G021082F02AtanDown = N3.frac (-41086959935) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-41086959935 : Int) * (-41086959935 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1688138276700295204225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G021082F02AtanDown * q11EdgeS004G021082F02AtanDown) = N3.frac (1688138276700295204225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082F02AtanDown ^ 2) = (q11EdgeS004G021082F02AtanDown * q11EdgeS004G021082F02AtanDown) := pow_two q11EdgeS004G021082F02AtanDown
  have hBridge10 : (q11EdgeS004G021082F02AtanDown ^ 2) = N3.frac (1688138276700295204225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8121421830966690663098018209355482950106256647629430575224609987483769094694812890625 : Int) * (1688138276700295204225 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (13710083054084265349141777346044599391653136852110852902623277363840609013931102951364311419788396962890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G021082F02AtanP4 * (q11EdgeS004G021082F02AtanDown ^ 2)) = N3.frac (13710083054084265349141777346044599391653136852110852902623277363840609013931102951364311419788396962890625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13710083054084265349141777346044599391653136852110852902623277363840609013931102951364311419788396962890625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (13710083054084265349141777346044599391653136852110852902623277363840609013931102951364311419788396962890625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G021082F02AtanP4 * (q11EdgeS004G021082F02AtanDown ^ 2)) = q11EdgeS004G021082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082F02AtanDown ^ 2) 4 q11EdgeS004G021082F02AtanP4 q11EdgeS004G021082F02AtanP5 q11EdgeS004G021082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e9b83267f7a08948 : q11EdgeS004G021082F02AtanP6 = N3.frac (23144515980339731877528390411563917331163756462450526412134898682245212499317291038853918139533867441835030821475359980712890625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G021082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082F02AtanP6_exact : (q11EdgeS004G021082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G021082F02AtanP6 := by
  have hBridge1 : q11EdgeS004G021082F02AtanP6 = N3.frac (23144515980339731877528390411563917331163756462450526412134898682245212499317291038853918139533867441835030821475359980712890625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_e9b83267f7a08948
  have hBridge2 : q11EdgeS004G021082F02AtanP5 = N3.frac (13710083054084265349141777346044599391653136852110852902623277363840609013931102951364311419788396962890625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e0de56853a2e3b83
  have hBridge3 : q11EdgeS004G021082F02AtanDown = N3.frac (-41086959935) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-41086959935 : Int) * (-41086959935 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1688138276700295204225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G021082F02AtanDown * q11EdgeS004G021082F02AtanDown) = N3.frac (1688138276700295204225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082F02AtanDown ^ 2) = (q11EdgeS004G021082F02AtanDown * q11EdgeS004G021082F02AtanDown) := pow_two q11EdgeS004G021082F02AtanDown
  have hBridge10 : (q11EdgeS004G021082F02AtanDown ^ 2) = N3.frac (1688138276700295204225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13710083054084265349141777346044599391653136852110852902623277363840609013931102951364311419788396962890625 : Int) * (1688138276700295204225 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (23144515980339731877528390411563917331163756462450526412134898682245212499317291038853918139533867441835030821475359980712890625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G021082F02AtanP5 * (q11EdgeS004G021082F02AtanDown ^ 2)) = N3.frac (23144515980339731877528390411563917331163756462450526412134898682245212499317291038853918139533867441835030821475359980712890625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23144515980339731877528390411563917331163756462450526412134898682245212499317291038853918139533867441835030821475359980712890625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (23144515980339731877528390411563917331163756462450526412134898682245212499317291038853918139533867441835030821475359980712890625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G021082F02AtanP5 * (q11EdgeS004G021082F02AtanDown ^ 2)) = q11EdgeS004G021082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082F02AtanDown ^ 2) 5 q11EdgeS004G021082F02AtanP5 q11EdgeS004G021082F02AtanP6 q11EdgeS004G021082F02AtanP5_exact hBridge19
def q11EdgeS004G021082F02AtanSeries : QI := ⟨((-40226651312098490215438174964750261198183437870467065326042072405307092037113719269703060332844428770241719154994227104827374765757396681287132420123748445 : Rat) / (1287 * 2 ^ 507)), ((-40226651311607861209019158473788214914906000069307945171675724467889124949553184209153189782378807354421214684839949760596019831602590800086563196101629859 : Rat) / (1287 * 2 ^ 507))⟩
def q11EdgeS004G021082F02AtanShifted : QI := ⟨((43810336732653928629836386593528218329110662862035133351472925465635385096190540052665963171327270235922890137961423725427192464611514963544713409081395504778782806665471 : Rat) / (613689422607421875 * 2 ^ 507)), ((43810336732887878771503517560347411185648683681199553909565743451938651492656401389459500284819598093306143823918892539655332280775379744407577928186736719063711250880257 : Rat) / (613689422607421875 * 2 ^ 507))⟩
def q11EdgeS004G021082F02AtanPositive : QI := ⟨((360091954325644782535223753433399074182121838325146821611635817769333271536513200532426066604478102651090424709804829112308765366053095691681703809721587502188467176368383 : Rat) / (613689422607421875 * 2 ^ 507)), ((360091954325878732678176545323180405279232056147429259781088138414711679651748897071471716814885962781464025261247966459939368305530000576117829623130686803893938166667009 : Rat) / (613689422607421875 * 2 ^ 507))⟩
def q11EdgeS004G021082F02AtanValue : QI := ⟨((1539773371727 : Rat) / 1099511627776), ((1539773371729 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_259cc8e0ee14986a : q11EdgeS004G021082F02AtanSeries.lo = N3.frac (-40226651312098490215438174964750261198183437870467065326042072405307092037113719269703060332844428770241719154994227104827374765757396681287132420123748445) (((1287 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G021082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cf7f00725061fef6 : q11EdgeS004G021082F02AtanSeries.hi = N3.frac (-40226651311607861209019158473788214914906000069307945171675724467889124949553184209153189782378807354421214684839949760596019831602590800086563196101629859) (((1287 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G021082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082F02AtanSeries_exact : atser q11EdgeS004G021082F02AtanRatio = q11EdgeS004G021082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G021082F02AtanRatio q11EdgeS004G021082F02AtanDown q11EdgeS004G021082F02AtanUp q11EdgeS004G021082F02AtanH0 q11EdgeS004G021082F02AtanP6 q11EdgeS004G021082F02AtanSeries
    q11EdgeS004G021082F02AtanDown_exact q11EdgeS004G021082F02AtanUp_exact q11EdgeS004G021082F02AtanH0_exact q11EdgeS004G021082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G021082F02AtanDown = N3.frac (-41086959935) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G021082F02AtanUp = N3.frac (-82173919869) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G021082F02AtanH0 = N3.frac (249187847328536940701787892147178789822334092394748245983457487354698198989593960785097006718691319809519932004633157751) (((99 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_85149146913159d0
  have hBridge7 : q11EdgeS004G021082F02AtanP6 = N3.frac (23144515980339731877528390411563917331163756462450526412134898682245212499317291038853918139533867441835030821475359980712890625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_e9b83267f7a08948
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-41086959935 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41086959934 rfl
  have hBridge11 : q11EdgeS004G021082F02AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((99 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt14 : (((99 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt15 : (-41086959935 : Int) * (249187847328536940701787892147178789822334092394748245983457487354698198989593960785097006718691319809519932004633157751 : Int) * (((99 * 2 ^ 429 : Nat) : Int) : Int) = (-10238371099476494064781829907519236060712026622407609387133842455718254035902104548695241860139296072646017277858286786887871706185 : Int) * 549755813888 * ((99 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G021082F02AtanDown * q11EdgeS004G021082F02AtanH0) = N3.frac (-10238371099476494064781829907519236060712026622407609387133842455718254035902104548695241860139296072646017277858286786887871706185) (((99 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G021082F02AtanDown) = N3.frac (41086959935) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-41086959935) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (41086959935 : Int) * (23144515980339731877528390411563917331163756462450526412134898682245212499317291038853918139533867441835030821475359980712890625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (950937800799185811340651303664964832077177388696802110615045879972693341805010751766125462916797751158276854241448253117252909847412109375 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G021082F02AtanDown) * q11EdgeS004G021082F02AtanP6) = N3.frac (950937800799185811340651303664964832077177388696802110615045879972693341805010751766125462916797751158276854241448253117252909847412109375) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (950937800799185811340651303664964832077177388696802110615045879972693341805010751766125462916797751158276854241448253117252909847412109375 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (950937800799185811340651303664964832077177388696802110615045879972693341805010751766125462916797751158276854241448253117252909847412109375 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G021082F02AtanDown) * q11EdgeS004G021082F02AtanP6) / (13 : Rat)) = N3.frac (950937800799185811340651303664964832077177388696802110615045879972693341805010751766125462916797751158276854241448253117252909847412109375) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((99 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt33 : ((-10238371099476494064781829907519236060712026622407609387133842455718254035902104548695241860139296072646017277858286786887871706185 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (950937800799185811340651303664964832077177388696802110615045879972693341805010751766125462916797751158276854241448253117252909847412109375 : Int) * ((99 * 2 ^ 429 : Nat) : Int)) * (((1287 * 2 ^ 507 : Nat) : Int) : Int) = (-40226651312098490215438174964750261198183437870467065326042072405307092037113719269703060332844428770241719154994227104827374765757396681287132420123748445 : Int) * ((99 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G021082F02AtanDown * q11EdgeS004G021082F02AtanH0) - (((-q11EdgeS004G021082F02AtanDown) * q11EdgeS004G021082F02AtanP6) / (13 : Rat))) = N3.frac (-40226651312098490215438174964750261198183437870467065326042072405307092037113719269703060332844428770241719154994227104827374765757396681287132420123748445) (((1287 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((99 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt38 : ((-10238371099476494064781829907519236060712026622407609387133842455718254035902104548695241860139296072646017277858286786887871706185 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (950937800799185811340651303664964832077177388696802110615045879972693341805010751766125462916797751158276854241448253117252909847412109375 : Int) * ((99 * 2 ^ 429 : Nat) : Int)) * (((1287 * 2 ^ 507 : Nat) : Int) : Int) = (-40226651312098301929753616725959615749225312207430314044919110438489190258029484676421382940715579077400061629039497766010234959003279465210982632526092195 : Int) * ((99 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G021082F02AtanDown * q11EdgeS004G021082F02AtanH0) + (((-q11EdgeS004G021082F02AtanDown) * q11EdgeS004G021082F02AtanP6) / (13 : Rat))) = N3.frac (-40226651312098301929753616725959615749225312207430314044919110438489190258029484676421382940715579077400061629039497766010234959003279465210982632526092195) (((1287 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-82173919869 : Int) * 549755813888 - (-41086959935 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS004G021082F02AtanUp - q11EdgeS004G021082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt48 : ((-40226651312098301929753616725959615749225312207430314044919110438489190258029484676421382940715579077400061629039497766010234959003279465210982632526092195 : Int) * 1099511627776 + (1 : Int) * ((1287 * 2 ^ 507 : Nat) : Int)) * (((1287 * 2 ^ 507 : Nat) : Int) : Int) = (-40226651311607861209019158473788214914906000069307945171675724467889124949553184209153189782378807354421214684839949760596019831602590800086563196101629859 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G021082F02AtanDown * q11EdgeS004G021082F02AtanH0) + (((-q11EdgeS004G021082F02AtanDown) * q11EdgeS004G021082F02AtanP6) / (13 : Rat))) + (q11EdgeS004G021082F02AtanUp - q11EdgeS004G021082F02AtanDown)) = N3.frac (-40226651311607861209019158473788214914906000069307945171675724467889124949553184209153189782378807354421214684839949760596019831602590800086563196101629859) (((1287 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G021082F02AtanSeries.lo = N3.frac (-40226651312098490215438174964750261198183437870467065326042072405307092037113719269703060332844428770241719154994227104827374765757396681287132420123748445) (((1287 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_259cc8e0ee14986a
  have hBridge53 : q11EdgeS004G021082F02AtanSeries.hi = N3.frac (-40226651311607861209019158473788214914906000069307945171675724467889124949553184209153189782378807354421214684839949760596019831602590800086563196101629859) (((1287 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cf7f00725061fef6
  have hInt54 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt55 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt56 : (-40226651312098490215438174964750261198183437870467065326042072405307092037113719269703060332844428770241719154994227104827374765757396681287132420123748445 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) = (-40226651312098490215438174964750261198183437870467065326042072405307092037113719269703060332844428770241719154994227104827374765757396681287132420123748445 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G021082F02AtanDown * q11EdgeS004G021082F02AtanH0) - (((-q11EdgeS004G021082F02AtanDown) * q11EdgeS004G021082F02AtanP6) / (13 : Rat))) = q11EdgeS004G021082F02AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt59 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt60 : (-40226651311607861209019158473788214914906000069307945171675724467889124949553184209153189782378807354421214684839949760596019831602590800086563196101629859 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) = (-40226651311607861209019158473788214914906000069307945171675724467889124949553184209153189782378807354421214684839949760596019831602590800086563196101629859 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G021082F02AtanDown * q11EdgeS004G021082F02AtanH0) + (((-q11EdgeS004G021082F02AtanDown) * q11EdgeS004G021082F02AtanP6) / (13 : Rat))) + (q11EdgeS004G021082F02AtanUp - q11EdgeS004G021082F02AtanDown)) = q11EdgeS004G021082F02AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_63af86bf91363e54 : q11EdgeS004G021082F02AtanShifted.lo = N3.frac (43810336732653928629836386593528218329110662862035133351472925465635385096190540052665963171327270235922890137961423725427192464611514963544713409081395504778782806665471) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G021082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bca7fc800aa7eb67 : q11EdgeS004G021082F02AtanShifted.hi = N3.frac (43810336732887878771503517560347411185648683681199553909565743451938651492656401389459500284819598093306143823918892539655332280775379744407577928186736719063711250880257) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G021082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082F02AtanShifted_exact : atanS q11EdgeS004G021082F02AtanReduced = q11EdgeS004G021082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G021082F02AtanReduced q11EdgeS004G021082F02AtanRatio q11EdgeS004G021082F02AtanIndex q11EdgeS004G021082F02AtanSeries q11EdgeS004G021082F02AtanShifted
    q11EdgeS004G021082F02AtanIndex_exact q11EdgeS004G021082F02AtanRatio_exact q11EdgeS004G021082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G021082F02AtanSeries.lo = N3.frac (-40226651312098490215438174964750261198183437870467065326042072405307092037113719269703060332844428770241719154994227104827374765757396681287132420123748445) (((1287 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_259cc8e0ee14986a
  have hBridge9 : q11EdgeS004G021082F02AtanSeries.hi = N3.frac (-40226651311607861209019158473788214914906000069307945171675724467889124949553184209153189782378807354421214684839949760596019831602590800086563196101629859) (((1287 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cf7f00725061fef6
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt12 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((244978663126864154172 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) + (-40226651312098490215438174964750261198183437870467065326042072405307092037113719269703060332844428770241719154994227104827374765757396681287132420123748445 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (43810336732653928629836386593528218329110662862035133351472925465635385096190540052665963171327270235922890137961423725427192464611514963544713409081395504778782806665471 : Int) * 1000000000000000000000 * ((1287 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G021082F02AtanSeries.lo) = N3.frac (43810336732653928629836386593528218329110662862035133351472925465635385096190540052665963171327270235922890137961423725427192464611514963544713409081395504778782806665471) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt17 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : ((244978663126864154174 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) + (-40226651311607861209019158473788214914906000069307945171675724467889124949553184209153189782378807354421214684839949760596019831602590800086563196101629859 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (43810336732887878771503517560347411185648683681199553909565743451938651492656401389459500284819598093306143823918892539655332280775379744407577928186736719063711250880257 : Int) * 1000000000000000000000 * ((1287 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G021082F02AtanSeries.hi) = N3.frac (43810336732887878771503517560347411185648683681199553909565743451938651492656401389459500284819598093306143823918892539655332280775379744407577928186736719063711250880257) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G021082F02AtanShifted.lo = N3.frac (43810336732653928629836386593528218329110662862035133351472925465635385096190540052665963171327270235922890137961423725427192464611514963544713409081395504778782806665471) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_63af86bf91363e54
  have hBridge21 : q11EdgeS004G021082F02AtanShifted.hi = N3.frac (43810336732887878771503517560347411185648683681199553909565743451938651492656401389459500284819598093306143823918892539655332280775379744407577928186736719063711250880257) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bca7fc800aa7eb67
  have hInt22 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (43810336732653928629836386593528218329110662862035133351472925465635385096190540052665963171327270235922890137961423725427192464611514963544713409081395504778782806665471 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (43810336732653928629836386593528218329110662862035133351472925465635385096190540052665963171327270235922890137961423725427192464611514963544713409081395504778782806665471 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G021082F02AtanSeries.lo) = q11EdgeS004G021082F02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt27 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt28 : (43810336732887878771503517560347411185648683681199553909565743451938651492656401389459500284819598093306143823918892539655332280775379744407577928186736719063711250880257 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (43810336732887878771503517560347411185648683681199553909565743451938651492656401389459500284819598093306143823918892539655332280775379744407577928186736719063711250880257 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G021082F02AtanSeries.hi) = q11EdgeS004G021082F02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G021082F02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_d111798873c80f1d : q11EdgeS004G021082F02AtanPositive.lo = N3.frac (360091954325644782535223753433399074182121838325146821611635817769333271536513200532426066604478102651090424709804829112308765366053095691681703809721587502188467176368383) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G021082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b17c388e805f6eff : q11EdgeS004G021082F02AtanPositive.hi = N3.frac (360091954325878732678176545323180405279232056147429259781088138414711679651748897071471716814885962781464025261247966459939368305530000576117829623130686803893938166667009) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G021082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082F02AtanPositive_exact : atanP q11EdgeS004G021082F02AtanMagnitude = q11EdgeS004G021082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G021082F02AtanMagnitude q11EdgeS004G021082F02AtanReduced q11EdgeS004G021082F02AtanShifted q11EdgeS004G021082F02AtanPositive
    q11EdgeS004G021082F02AtanReduced_exact q11EdgeS004G021082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G021082F02AtanMagnitude = N3.frac (6594431530632774764789) (1134563147525000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1134563147525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1134563147524999999999 rfl
  have hInt7 : (1 : Int) * 1134563147525000000000 < (6594431530632774764789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5459868383107774764788 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G021082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G021082F02AtanShifted.lo = N3.frac (43810336732653928629836386593528218329110662862035133351472925465635385096190540052665963171327270235922890137961423725427192464611514963544713409081395504778782806665471) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_63af86bf91363e54
  have hBridge24 : q11EdgeS004G021082F02AtanShifted.hi = N3.frac (43810336732887878771503517560347411185648683681199553909565743451938651492656401389459500284819598093306143823918892539655332280775379744407577928186736719063711250880257) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bca7fc800aa7eb67
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt32 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt33 : ((157079632679489661923 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) - (43810336732887878771503517560347411185648683681199553909565743451938651492656401389459500284819598093306143823918892539655332280775379744407577928186736719063711250880257 : Int) * 100000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (360091954325644782535223753433399074182121838325146821611635817769333271536513200532426066604478102651090424709804829112308765366053095691681703809721587502188467176368383 : Int) * 100000000000000000000 * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G021082F02AtanShifted.hi) = N3.frac (360091954325644782535223753433399074182121838325146821611635817769333271536513200532426066604478102651090424709804829112308765366053095691681703809721587502188467176368383) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) - (43810336732653928629836386593528218329110662862035133351472925465635385096190540052665963171327270235922890137961423725427192464611514963544713409081395504778782806665471 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (360091954325878732678176545323180405279232056147429259781088138414711679651748897071471716814885962781464025261247966459939368305530000576117829623130686803893938166667009 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G021082F02AtanShifted.lo) = N3.frac (360091954325878732678176545323180405279232056147429259781088138414711679651748897071471716814885962781464025261247966459939368305530000576117829623130686803893938166667009) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G021082F02AtanPositive.lo = N3.frac (360091954325644782535223753433399074182121838325146821611635817769333271536513200532426066604478102651090424709804829112308765366053095691681703809721587502188467176368383) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d111798873c80f1d
  have hBridge46 : q11EdgeS004G021082F02AtanPositive.hi = N3.frac (360091954325878732678176545323180405279232056147429259781088138414711679651748897071471716814885962781464025261247966459939368305530000576117829623130686803893938166667009) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b17c388e805f6eff
  have hInt47 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt48 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt49 : (360091954325644782535223753433399074182121838325146821611635817769333271536513200532426066604478102651090424709804829112308765366053095691681703809721587502188467176368383 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (360091954325644782535223753433399074182121838325146821611635817769333271536513200532426066604478102651090424709804829112308765366053095691681703809721587502188467176368383 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G021082F02AtanShifted.hi) = q11EdgeS004G021082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (360091954325878732678176545323180405279232056147429259781088138414711679651748897071471716814885962781464025261247966459939368305530000576117829623130686803893938166667009 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (360091954325878732678176545323180405279232056147429259781088138414711679651748897071471716814885962781464025261247966459939368305530000576117829623130686803893938166667009 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G021082F02AtanShifted.lo) = q11EdgeS004G021082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G021082F02AtanValue_exact : atanI q11EdgeS004G021082F02AtanArgument = q11EdgeS004G021082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G021082F02AtanArgument q11EdgeS004G021082F02AtanMagnitude q11EdgeS004G021082F02AtanPositive q11EdgeS004G021082F02AtanValue
    q11EdgeS004G021082F02AtanMagnitude_exact q11EdgeS004G021082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G021082F02AtanArgument = N3.frac (6594431530632774764789) (1134563147525000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1134563147525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1134563147524999999999 rfl
  have hInt7 : (0 : Int) * 1134563147525000000000 ≤ (6594431530632774764789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6594431530632774764789 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G021082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G021082F02AtanPositive.lo = N3.frac (360091954325644782535223753433399074182121838325146821611635817769333271536513200532426066604478102651090424709804829112308765366053095691681703809721587502188467176368383) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d111798873c80f1d
  have hBridge10 : q11EdgeS004G021082F02AtanPositive.hi = N3.frac (360091954325878732678176545323180405279232056147429259781088138414711679651748897071471716814885962781464025261247966459939368305530000576117829623130686803893938166667009) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b17c388e805f6eff
  have hInt11 : 0 < ((613689422607421875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt12 : (1539773371727 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) ≤ (360091954325644782535223753433399074182121838325146821611635817769333271536513200532426066604478102651090424709804829112308765366053095691681703809721587502188467176368383 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 219060216598355341314142949158537193249055432284163291289897251714027396873173164235999602084900479944852247386154946805561897430118701269763962379723507423147272551006208 rfl
  have hInt13 : (360091954325644782535223753433399074182121838325146821611635817769333271536513200532426066604478102651090424709804829112308765366053095691681703809721587502188467176368383 : Int) * 1099511627776 < ((1539773371727 : Int)+1) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 38071967994072306800296451465066329022845099530865052464069788736395222509933290362069771012233226735640377276453073909090361430632916214344546837044492576852727448993791 rfl
  have hBridge14 : (rdn q11EdgeS004G021082F02AtanPositive.lo) = N3.frac (1539773371727) 1099511627776 := root129_rdn_cert (1539773371727 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((613689422607421875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt16 : ((1539773371729 : Int)-1) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) < (360091954325878732678176545323180405279232056147429259781088138414711679651748897071471716814885962781464025261247966459939368305530000576117829623130686803893938166667009 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 219158934502379799056946083814597198436844375781729738756634569530053665037319114055793417799775894599614793721210340827491738014056944786226274191162848891136250147241983 rfl
  have hInt17 : (360091954325878732678176545323180405279232056147429259781088138414711679651748897071471716814885962781464025261247966459939368305530000576117829623130686803893938166667009 : Int) * 1099511627776 ≤ (1539773371729 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 37973250090047849057493316809006323835056156033298604997332470920368954345787340542275955297357812080877830941397679887160520846694672697882235025605151108863749852758016 rfl
  have hBridge18 : (rup q11EdgeS004G021082F02AtanPositive.hi) = N3.frac (1539773371729) 1099511627776 := root129_rup_cert (1539773371729 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G021082F02AtanValue.lo = N3.frac (1539773371727) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G021082F02AtanValue.hi = N3.frac (1539773371729) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1539773371727 : Int) * 1099511627776 = (1539773371727 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G021082F02AtanPositive.lo) = q11EdgeS004G021082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1539773371729 : Int) * 1099511627776 = (1539773371729 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G021082F02AtanPositive.hi) = q11EdgeS004G021082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G021082F02 : EV := ⟨⟨((3873511433077 : Rat) / 1099511627776), ((3873511440809 : Rat) / 1099511627776)⟩, ⟨((1684181093379 : Rat) / 1099511627776), ((3368362190149 : Rat) / 2199023255552)⟩, ⟨((1539773371727 : Rat) / 1099511627776), ((1539773371729 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G021082F02AtU_exact : edge q11EdgeS004G021082F02U q11EdgeS004G021082Y = q11EdgeS004G021082F02 := by
  refine q11Edge082_exact q11EdgeS004G021082F02U q11EdgeS004G021082Y q11EdgeS004G021082F02LogArgument q11EdgeS004G021082F02AtanArgument q11EdgeS004G021082F02LogValue q11EdgeS004G021082F02AtanValue q11EdgeS004G021082F02
    q11EdgeS004G021082F02LogArgument_exact q11EdgeS004G021082F02AtanArgument_exact q11EdgeS004G021082F02LogValue_exact q11EdgeS004G021082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G021082F02U = N3.frac (6594431530632774764789) (1446370555210134805000) := rfl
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
  have hInt18 : (0 : Int) * 1446370555210134805000 ≤ (6594431530632774764789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6594431530632774764789 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G021082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (289274111042026961 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 289274111042026960 rfl
  have hInt22 : (0 : Int) * 289274111042026961 ≤ (226912629505000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 226912629505000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G021082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G021082F02LogValue.lo = N3.frac (1684181093379) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G021082F02LogValue.hi = N3.frac (3368362190149) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1684181093379 : Int) * (1099511627776 : Int) = (1684181093379 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082F02LogValue.lo) = N3.frac (1684181093379) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3368362190149 : Int) * (2199023255552 : Int) = (3368362190149 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082F02LogValue.hi) = N3.frac (3368362190149) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G021082F02AtanValue.lo = N3.frac (1539773371727) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G021082F02AtanValue.hi = N3.frac (1539773371729) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1684181093379 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (584669465603 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082F02LogValue.lo) - (1 : Rat)) = N3.frac (584669465603) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1446370555210134805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1590301243526372197177942343680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (6594431530632774764789 : Int) * (584669465603 : Int) * (1590301243526372197177942343680000 : Int) = (3855562758970637746166248651052767 : Int) * 1446370555210134805000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G021082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082F02LogValue.lo) - (1 : Rat))) = N3.frac (3855562758970637746166248651052767) (1590301243526372197177942343680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (289274111042026961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4969691386019913116181069824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (226912629505000000 : Int) * (1539773371727 : Int) * (4969691386019913116181069824 : Int) = (5459281634693021765705234375 : Int) * 289274111042026961 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G021082Y * q11EdgeS004G021082F02AtanValue.lo) = N3.frac (5459281634693021765705234375) (4969691386019913116181069824) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1590301243526372197177942343680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4969691386019913116181069824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1590301243526372197177942343680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((3855562758970637746166248651052767 : Int) * 4969691386019913116181069824 + (5459281634693021765705234375 : Int) * 1590301243526372197177942343680000) * (1590301243526372197177942343680000 : Int) = (5602532882072404711191923651052767 : Int) * 1590301243526372197177942343680000 * 4969691386019913116181069824 := rfl
  have hBridge57 : ((q11EdgeS004G021082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G021082Y * q11EdgeS004G021082F02AtanValue.lo)) = N3.frac (5602532882072404711191923651052767) (1590301243526372197177942343680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3368362190149 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1169338934597 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082F02LogValue.hi) - (1 : Rat)) = N3.frac (1169338934597) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1446370555210134805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (3180602487052744394355884687360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (6594431530632774764789 : Int) * (1169338934597 : Int) * (3180602487052744394355884687360000 : Int) = (7711125540302992812708236529505033 : Int) * 1446370555210134805000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G021082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082F02LogValue.hi) - (1 : Rat))) = N3.frac (7711125540302992812708236529505033) (3180602487052744394355884687360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (289274111042026961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4969691386019913116181069824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (226912629505000000 : Int) * (1539773371729 : Int) * (4969691386019913116181069824 : Int) = (5459281634700112785377265625 : Int) * 289274111042026961 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G021082Y * q11EdgeS004G021082F02AtanValue.hi) = N3.frac (5459281634700112785377265625) (4969691386019913116181069824) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (3180602487052744394355884687360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4969691386019913116181069824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (3180602487052744394355884687360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((7711125540302992812708236529505033 : Int) * 4969691386019913116181069824 + (5459281634700112785377265625 : Int) * 3180602487052744394355884687360000) * (3180602487052744394355884687360000 : Int) = (11205065786511064995349686529505033 : Int) * 3180602487052744394355884687360000 * 4969691386019913116181069824 := rfl
  have hBridge77 : ((q11EdgeS004G021082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G021082Y * q11EdgeS004G021082F02AtanValue.hi)) = N3.frac (11205065786511064995349686529505033) (3180602487052744394355884687360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1590301243526372197177942343680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3873511433077 : Int) * 1590301243526372197177942343680000 ≤ (5602532882072404711191923651052767 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21213759662475871744006335496192 rfl
  have hInt80 : (5602532882072404711191923651052767 : Int) * 1099511627776 < ((3873511433077 : Int)+1) * 1590301243526372197177942343680000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1569087483863896325433936008183807 rfl
  have hBridge81 : (rdn ((q11EdgeS004G021082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G021082Y * q11EdgeS004G021082F02AtanValue.lo))) = N3.frac (3873511433077) 1099511627776 := root129_rdn_cert (3873511433077 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (3180602487052744394355884687360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3873511440809 : Int)-1) * 3180602487052744394355884687360000 < (11205065786511064995349686529505033 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2762672400259467938080859627716607 rfl
  have hInt84 : (11205065786511064995349686529505033 : Int) * 1099511627776 ≤ (3873511440809 : Int) * 3180602487052744394355884687360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 417930086793276456275025059643392 rfl
  have hBridge85 : (rup ((q11EdgeS004G021082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G021082Y * q11EdgeS004G021082F02AtanValue.hi))) = N3.frac (3873511440809) 1099511627776 := root129_rup_cert (3873511440809 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G021082F02.g.lo = N3.frac (3873511433077) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3873511433077 : Int) * 1099511627776 = (3873511433077 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G021082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G021082Y * q11EdgeS004G021082F02AtanValue.lo))) = q11EdgeS004G021082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G021082F02.g.hi = N3.frac (3873511440809) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3873511440809 : Int) * 1099511627776 = (3873511440809 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G021082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G021082Y * q11EdgeS004G021082F02AtanValue.hi))) = q11EdgeS004G021082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G021082F02.l.lo = N3.frac (1684181093379) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1684181093379 : Int) * 1099511627776 = (1684181093379 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082F02LogValue.lo) = q11EdgeS004G021082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G021082F02.l.hi = N3.frac (3368362190149) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3368362190149 : Int) * 2199023255552 = (3368362190149 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082F02LogValue.hi) = q11EdgeS004G021082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G021082F02.a.lo = N3.frac (1539773371727) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1539773371727 : Int) * 1099511627776 = (1539773371727 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G021082F02AtanValue.lo = q11EdgeS004G021082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G021082F02.a.hi = N3.frac (1539773371729) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1539773371729 : Int) * 1099511627776 = (1539773371729 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G021082F02AtanValue.hi = q11EdgeS004G021082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G021082F02_exact : edge (q11EdgeS004G021082X + frequencyEdge 2) q11EdgeS004G021082Y = q11EdgeS004G021082F02 := by
  rw [q11EdgeS004G021082F02U_exact]
  exact q11EdgeS004G021082F02AtU_exact

end Li2Lean.P0.Q11Data
end
