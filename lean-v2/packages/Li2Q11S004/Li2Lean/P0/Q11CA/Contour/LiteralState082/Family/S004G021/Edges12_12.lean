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
def q11EdgeS004G021082F03U : Rat := ((8040802085842909569789 : Rat) / 1446370555210134805000)
def q11EdgeS004G021082F03LogArgument : Rat := ((65941731719417520191787809962971877061504521 : Rat) / 2091987782978873614109490186272388025000000)
def q11EdgeS004G021082F03AtanArgument : Rat := ((8040802085842909569789 : Rat) / 1134563147525000000000)
theorem q11EdgeS004G021082F03U_exact : q11EdgeS004G021082X + frequencyEdge 3 = q11EdgeS004G021082F03U := by
  have hBridge1 : q11EdgeS004G021082X = N3.frac (2978505142607437752289) (1446370555210134805000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1446370555210134805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1446370555210134805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((2978505142607437752289 : Int) * 2 + (7 : Int) * 1446370555210134805000) * (1446370555210134805000 : Int) = (8040802085842909569789 : Int) * 1446370555210134805000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G021082X + frequencyEdge 3) = N3.frac (8040802085842909569789) (1446370555210134805000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G021082F03U = N3.frac (8040802085842909569789) (1446370555210134805000) := rfl
  have hInt9 : (1446370555210134805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1446370555210134805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8040802085842909569789 : Int) * 1446370555210134805000 = (8040802085842909569789 : Int) * 1446370555210134805000 := rfl
  have hBridge12 : (q11EdgeS004G021082X + frequencyEdge 3) = q11EdgeS004G021082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G021082F03LogArgument_exact : q11EdgeS004G021082F03U ^ 2 + q11EdgeS004G021082Y ^ 2 = q11EdgeS004G021082F03LogArgument := by
  have hBridge1 : q11EdgeS004G021082F03U = N3.frac (8040802085842909569789) (1446370555210134805000) := rfl
  have hInt2 : (1446370555210134805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1446370555210134805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2091987782978873614109490186272388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8040802085842909569789 : Int) * (8040802085842909569789 : Int) * (2091987782978873614109490186272388025000000 : Int) = (64654498183695685278162184962971877061504521 : Int) * 1446370555210134805000 * 1446370555210134805000 := rfl
  have hBridge6 : (q11EdgeS004G021082F03U * q11EdgeS004G021082F03U) = N3.frac (64654498183695685278162184962971877061504521) (2091987782978873614109490186272388025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082F03U ^ 2) = (q11EdgeS004G021082F03U * q11EdgeS004G021082F03U) := pow_two q11EdgeS004G021082F03U
  have hBridge8 : (q11EdgeS004G021082F03U ^ 2) = N3.frac (64654498183695685278162184962971877061504521) (2091987782978873614109490186272388025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((64654498183695685278162184962971877061504521 : Int) * 83679511319154944564379607450895521 + (51489341428873396545025000000000000 : Int) * 2091987782978873614109490186272388025000000) * (2091987782978873614109490186272388025000000 : Int) = (65941731719417520191787809962971877061504521 : Int) * 2091987782978873614109490186272388025000000 * 83679511319154944564379607450895521 := rfl
  have hBridge21 : ((q11EdgeS004G021082F03U ^ 2) + (q11EdgeS004G021082Y ^ 2)) = N3.frac (65941731719417520191787809962971877061504521) (2091987782978873614109490186272388025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G021082F03LogArgument = N3.frac (65941731719417520191787809962971877061504521) (2091987782978873614109490186272388025000000) := rfl
  have hInt23 : (2091987782978873614109490186272388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2091987782978873614109490186272388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (65941731719417520191787809962971877061504521 : Int) * 2091987782978873614109490186272388025000000 = (65941731719417520191787809962971877061504521 : Int) * 2091987782978873614109490186272388025000000 := rfl
  have hBridge26 : ((q11EdgeS004G021082F03U ^ 2) + (q11EdgeS004G021082Y ^ 2)) = q11EdgeS004G021082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G021082F03AtanArgument_exact : q11EdgeS004G021082F03U / q11EdgeS004G021082Y = q11EdgeS004G021082F03AtanArgument := by
  have hBridge1 : q11EdgeS004G021082F03U = N3.frac (8040802085842909569789) (1446370555210134805000) := rfl
  have hBridge2 : q11EdgeS004G021082Y = N3.frac (226912629505000000) (289274111042026961) := rfl
  have hInt3 : (1446370555210134805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (289274111042026961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1134563147525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (226912629505000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8040802085842909569789 : Int) * 289274111042026961 * (1134563147525000000000 : Int) = (8040802085842909569789 : Int) * 1446370555210134805000 * (226912629505000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G021082F03U / q11EdgeS004G021082Y) = N3.frac (8040802085842909569789) (1134563147525000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G021082F03AtanArgument = N3.frac (8040802085842909569789) (1134563147525000000000) := rfl
  have hInt10 : (1134563147525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1134563147525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8040802085842909569789 : Int) * 1134563147525000000000 = (8040802085842909569789 : Int) * 1134563147525000000000 := rfl
  have hBridge13 : (q11EdgeS004G021082F03U / q11EdgeS004G021082Y) = q11EdgeS004G021082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G021082F03LogK : Int := 5
def q11EdgeS004G021082F03LogDown : Rat := ((541528174267 : Rat) / 549755813888)
def q11EdgeS004G021082F03LogUp : Rat := ((1083056348535 : Rat) / 1099511627776)
def q11EdgeS004G021082F03LogY : Rat := ((-8227639621 : Rat) / 1091283988155)
theorem q11EdgeS004G021082F03LogK_exact : logRed q11EdgeS004G021082F03LogArgument = q11EdgeS004G021082F03LogK := by
  have hBridge1 : q11EdgeS004G021082F03LogArgument = N3.frac (65941731719417520191787809962971877061504521) (2091987782978873614109490186272388025000000) := rfl
  have hInt2 : (2091987782978873614109490186272388025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (79792312855209475474945559521832873477881 : Int) * 65941731719417520191787809962971877061504521 + (-2515140542588526605536903191576071860958067 : Int) * 2091987782978873614109490186272388025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G021082F03LogArgument.num = (65941731719417520191787809962971877061504521 : Int) ∧ q11EdgeS004G021082F03LogArgument.den = (2091987782978873614109490186272388025000000 : Nat) := N3.canonical hInt2 (79792312855209475474945559521832873477881) (-2515140542588526605536903191576071860958067) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 65941731719417520191787809962971877061504521 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (65941731719417520191787809962971877061504521 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 65941731719417520191787809962971877061504521 = 145 := N3.log2 hInt5 hInt6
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
  have hInt21 : (65941731719417520191787809962971877061504521 : Int) * 1 * (66943609055323955651503685960716416800000000 : Int) = (65941731719417520191787809962971877061504521 : Int) * 2091987782978873614109490186272388025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS004G021082F03LogArgument / pow2z (5 : Int)) = N3.frac (65941731719417520191787809962971877061504521) (66943609055323955651503685960716416800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (65941731719417520191787809962971877061504521 : Int) * 3 ≤ (4 : Int) * 66943609055323955651503685960716416800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 69949241063043262030651313953950036015486437 rfl
  have hBridge42 : (q11EdgeS004G021082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (66943609055323955651503685960716416800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 66943609055323955651503685960716416799999999 rfl
  have hInt45 : (2 : Int) * 66943609055323955651503685960716416800000000 ≤ (65941731719417520191787809962971877061504521 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 63937977047604649272356057967482797584513563 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G021082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 140 = 5 := rfl
  have he : (Nat.log2 q11EdgeS004G021082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G021082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 65941731719417520191787809962971877061504521 : Int) - (Nat.log2 2091987782978873614109490186272388025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G021082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS004G021082F03LogDown_exact : rdn (q11EdgeS004G021082F03LogArgument / pow2z q11EdgeS004G021082F03LogK) = q11EdgeS004G021082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G021082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G021082F03LogK]
  have hBridge8 : pow2z q11EdgeS004G021082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082F03LogArgument = N3.frac (65941731719417520191787809962971877061504521) (2091987782978873614109490186272388025000000) := rfl
  have hInt10 : (2091987782978873614109490186272388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (66943609055323955651503685960716416800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (65941731719417520191787809962971877061504521 : Int) * 1 * (66943609055323955651503685960716416800000000 : Int) = (65941731719417520191787809962971877061504521 : Int) * 2091987782978873614109490186272388025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G021082F03LogArgument / pow2z q11EdgeS004G021082F03LogK) = N3.frac (65941731719417520191787809962971877061504521) (66943609055323955651503685960716416800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (66943609055323955651503685960716416800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1083056348534 : Int) * 66943609055323955651503685960716416800000000 ≤ (65941731719417520191787809962971877061504521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38268332271427496925996688328578581093175296 rfl
  have hInt18 : (65941731719417520191787809962971877061504521 : Int) * 1099511627776 < ((1083056348534 : Int)+1) * 66943609055323955651503685960716416800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28675276783896458725506997632137835706824703 rfl
  have hBridge19 : (rdn (q11EdgeS004G021082F03LogArgument / pow2z q11EdgeS004G021082F03LogK)) = N3.frac (1083056348534) 1099511627776 := root129_rdn_cert (1083056348534 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G021082F03LogDown = N3.frac (541528174267) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1083056348534 : Int) * 549755813888 = (541528174267 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G021082F03LogArgument / pow2z q11EdgeS004G021082F03LogK)) = q11EdgeS004G021082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G021082F03LogUp_exact : rup (q11EdgeS004G021082F03LogArgument / pow2z q11EdgeS004G021082F03LogK) = q11EdgeS004G021082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G021082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G021082F03LogK]
  have hBridge8 : pow2z q11EdgeS004G021082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082F03LogArgument = N3.frac (65941731719417520191787809962971877061504521) (2091987782978873614109490186272388025000000) := rfl
  have hInt10 : (2091987782978873614109490186272388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (66943609055323955651503685960716416800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (65941731719417520191787809962971877061504521 : Int) * 1 * (66943609055323955651503685960716416800000000 : Int) = (65941731719417520191787809962971877061504521 : Int) * 2091987782978873614109490186272388025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G021082F03LogArgument / pow2z q11EdgeS004G021082F03LogK) = N3.frac (65941731719417520191787809962971877061504521) (66943609055323955651503685960716416800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (66943609055323955651503685960716416800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1083056348535 : Int)-1) * 66943609055323955651503685960716416800000000 < (65941731719417520191787809962971877061504521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38268332271427496925996688328578581093175295 rfl
  have hInt18 : (65941731719417520191787809962971877061504521 : Int) * 1099511627776 ≤ (1083056348535 : Int) * 66943609055323955651503685960716416800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28675276783896458725506997632137835706824704 rfl
  have hBridge19 : (rup (q11EdgeS004G021082F03LogArgument / pow2z q11EdgeS004G021082F03LogK)) = N3.frac (1083056348535) 1099511627776 := root129_rup_cert (1083056348535 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G021082F03LogUp = N3.frac (1083056348535) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1083056348535 : Int) * 1099511627776 = (1083056348535 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G021082F03LogArgument / pow2z q11EdgeS004G021082F03LogK)) = q11EdgeS004G021082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G021082F03LogY_exact : logCoordinate q11EdgeS004G021082F03LogDown = q11EdgeS004G021082F03LogY := by
  have hBridge1 : q11EdgeS004G021082F03LogDown = N3.frac (541528174267) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((541528174267 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-8227639621 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G021082F03LogDown - (1 : Rat)) = N3.frac (-8227639621) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((541528174267 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1091283988155 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G021082F03LogDown + (1 : Rat)) = N3.frac (1091283988155) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1091283988155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1091283988155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-8227639621 : Int) * 549755813888 * (1091283988155 : Int) = (-8227639621 : Int) * 549755813888 * (1091283988155 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G021082F03LogDown - (1 : Rat)) / (q11EdgeS004G021082F03LogDown + (1 : Rat))) = N3.frac (-8227639621) (1091283988155) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G021082F03LogDown = ((q11EdgeS004G021082F03LogDown - (1 : Rat)) / (q11EdgeS004G021082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G021082F03LogDown = N3.frac (-8227639621) (1091283988155) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G021082F03LogY = N3.frac (-8227639621) (1091283988155) := rfl
  have hInt23 : (1091283988155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1091283988155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-8227639621 : Int) * 1091283988155 = (-8227639621 : Int) * 1091283988155 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G021082F03LogDown = q11EdgeS004G021082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G021082F03LogH0 : Rat := ((20494355979916853387627531110159415526453237333378812288110397937586489177136240303950559795798133308903123223630220182748 : Rat) / 20493967655624389249237027074945083828381458365867328269572991190159547446806688191948335790925600182837469105809111328125)
def q11EdgeS004G021082F03LogH1 : Rat := ((5736460900915939069756021797548456745613348438833070825637124265947477463586422041462446705835703 : Rat) / 17208795761920373805630377222205518129910316921976047417028817840419227776080744603795848114453125)
def q11EdgeS004G021082F03LogH2 : Rat := ((2890164374742082185999000911381226722431891628246821371117070875868074208 : Rat) / 14450235140007887718178112985647668877173911795383420794076249245754578125)
def q11EdgeS004G021082F03LogH3 : Rat := ((1733486680638129979332971708856915060066388301263 : Rat) / 12133870288795688031413052958713238883598911383125)
def q11EdgeS004G021082F03LogH4 : Rat := ((161734782929900017587124 : Rat) / 1455545352315367109260475)
def q11EdgeS004G021082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G021082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G021082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G021082F03LogP1 : Rat := ((67694053733049023641 : Rat) / 1190900742803482180304025)
def q11EdgeS004G021082F03LogP2 : Rat := ((4582484910812928453265085007023376896881 : Rat) / 1418244579209885614061265930239209739641431200625)
def q11EdgeS004G021082F03LogP3 : Rat := ((310206979783456741521566853780904710849792010614373388163721 : Rat) / 1688988522858064798228610608712065193435911768291568664242678483270015625)
def q11EdgeS004G021082F03LogP4 : Rat := ((20999167957828172840654637219231700792815903023603407488933222805641784907528161 : Rat) / 2011417686458225509749005129868177443755751328542654892899472215113935714087359758885229000390625)
def q11EdgeS004G021082F03LogP5 : Rat := ((1421518804086541665927749530299318657585879292852212656046660135429090176868036562582580891762254201 : Rat) / 2395398816891162379780951216552022785135495133672804602937102866382284766509872645812143144393901320071911973406259765625)
def q11EdgeS004G021082F03LogP6 : Rat := ((96228370306373939542982699951409572704819253332803818439487379302231575389935627815461253265592015422190194940300565841 : Rat) / 2852682230346267675417013698203328864880542769650900139492446540001802017464943660751202054386582897621122893318812460322985253595502187744140625)
theorem q11EdgeS004G021082F03LogH6_exact : hsum (q11EdgeS004G021082F03LogY ^ 2) 6 0 = q11EdgeS004G021082F03LogH6 := by
  have hBridge1 : q11EdgeS004G021082F03LogY = N3.frac (-8227639621) (1091283988155) := rfl
  have hInt2 : (1091283988155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1091283988155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1190900742803482180304025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-8227639621 : Int) * (-8227639621 : Int) * (1190900742803482180304025 : Int) = (67694053733049023641 : Int) * 1091283988155 * 1091283988155 := rfl
  have hBridge6 : (q11EdgeS004G021082F03LogY * q11EdgeS004G021082F03LogY) = N3.frac (67694053733049023641) (1190900742803482180304025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082F03LogY ^ 2) = (q11EdgeS004G021082F03LogY * q11EdgeS004G021082F03LogY) := pow_two q11EdgeS004G021082F03LogY
  have hBridge8 : (q11EdgeS004G021082F03LogY ^ 2) = N3.frac (67694053733049023641) (1190900742803482180304025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G021082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G021082F03LogH5_exact : hsum (q11EdgeS004G021082F03LogY ^ 2) 5 1 = q11EdgeS004G021082F03LogH5 := by
  have hBridge1 : q11EdgeS004G021082F03LogY = N3.frac (-8227639621) (1091283988155) := rfl
  have hInt2 : (1091283988155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1091283988155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1190900742803482180304025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-8227639621 : Int) * (-8227639621 : Int) * (1190900742803482180304025 : Int) = (67694053733049023641 : Int) * 1091283988155 * 1091283988155 := rfl
  have hBridge6 : (q11EdgeS004G021082F03LogY * q11EdgeS004G021082F03LogY) = N3.frac (67694053733049023641) (1190900742803482180304025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082F03LogY ^ 2) = (q11EdgeS004G021082F03LogY * q11EdgeS004G021082F03LogY) := pow_two q11EdgeS004G021082F03LogY
  have hBridge8 : (q11EdgeS004G021082F03LogY ^ 2) = N3.frac (67694053733049023641) (1190900742803482180304025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G021082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1190900742803482180304025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (67694053733049023641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1190900742803482180304025 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G021082F03LogY ^ 2) * q11EdgeS004G021082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G021082F03LogY ^ 2) * q11EdgeS004G021082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G021082F03LogY ^ 2) * q11EdgeS004G021082F03LogH6)) = q11EdgeS004G021082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G021082F03LogY ^ 2) 5 0 q11EdgeS004G021082F03LogH6 q11EdgeS004G021082F03LogH5 q11EdgeS004G021082F03LogH6_exact hBridge32
theorem q11EdgeS004G021082F03LogH4_exact : hsum (q11EdgeS004G021082F03LogY ^ 2) 4 2 = q11EdgeS004G021082F03LogH4 := by
  have hBridge1 : q11EdgeS004G021082F03LogY = N3.frac (-8227639621) (1091283988155) := rfl
  have hInt2 : (1091283988155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1091283988155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1190900742803482180304025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-8227639621 : Int) * (-8227639621 : Int) * (1190900742803482180304025 : Int) = (67694053733049023641 : Int) * 1091283988155 * 1091283988155 := rfl
  have hBridge6 : (q11EdgeS004G021082F03LogY * q11EdgeS004G021082F03LogY) = N3.frac (67694053733049023641) (1190900742803482180304025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082F03LogY ^ 2) = (q11EdgeS004G021082F03LogY * q11EdgeS004G021082F03LogY) := pow_two q11EdgeS004G021082F03LogY
  have hBridge8 : (q11EdgeS004G021082F03LogY ^ 2) = N3.frac (67694053733049023641) (1190900742803482180304025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082F03LogH4 = N3.frac (161734782929900017587124) (1455545352315367109260475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G021082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1190900742803482180304025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13099908170838303983344275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (67694053733049023641 : Int) * (1 : Int) * (13099908170838303983344275 : Int) = (67694053733049023641 : Int) * 1190900742803482180304025 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G021082F03LogY ^ 2) * q11EdgeS004G021082F03LogH5) = N3.frac (67694053733049023641) (13099908170838303983344275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13099908170838303983344275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1455545352315367109260475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13099908170838303983344275 + (67694053733049023641 : Int) * 9) * (1455545352315367109260475 : Int) = (161734782929900017587124 : Int) * 9 * 13099908170838303983344275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G021082F03LogY ^ 2) * q11EdgeS004G021082F03LogH5)) = N3.frac (161734782929900017587124) (1455545352315367109260475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1455545352315367109260475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1455545352315367109260475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (161734782929900017587124 : Int) * 1455545352315367109260475 = (161734782929900017587124 : Int) * 1455545352315367109260475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G021082F03LogY ^ 2) * q11EdgeS004G021082F03LogH5)) = q11EdgeS004G021082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G021082F03LogY ^ 2) 4 1 q11EdgeS004G021082F03LogH5 q11EdgeS004G021082F03LogH4 q11EdgeS004G021082F03LogH5_exact hBridge32
theorem q11EdgeS004G021082F03LogH3_exact : hsum (q11EdgeS004G021082F03LogY ^ 2) 3 3 = q11EdgeS004G021082F03LogH3 := by
  have hBridge1 : q11EdgeS004G021082F03LogY = N3.frac (-8227639621) (1091283988155) := rfl
  have hInt2 : (1091283988155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1091283988155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1190900742803482180304025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-8227639621 : Int) * (-8227639621 : Int) * (1190900742803482180304025 : Int) = (67694053733049023641 : Int) * 1091283988155 * 1091283988155 := rfl
  have hBridge6 : (q11EdgeS004G021082F03LogY * q11EdgeS004G021082F03LogY) = N3.frac (67694053733049023641) (1190900742803482180304025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082F03LogY ^ 2) = (q11EdgeS004G021082F03LogY * q11EdgeS004G021082F03LogY) := pow_two q11EdgeS004G021082F03LogY
  have hBridge8 : (q11EdgeS004G021082F03LogY ^ 2) = N3.frac (67694053733049023641) (1190900742803482180304025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082F03LogH3 = N3.frac (1733486680638129979332971708856915060066388301263) (12133870288795688031413052958713238883598911383125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G021082F03LogH4 = N3.frac (161734782929900017587124) (1455545352315367109260475) := rfl
  have hInt19 : (1190900742803482180304025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1455545352315367109260475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1733410041256526861630436136959034126228415911875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (67694053733049023641 : Int) * (161734782929900017587124 : Int) * (1733410041256526861630436136959034126228415911875 : Int) = (10948483086159671790795985411561976853198484 : Int) * 1190900742803482180304025 * 1455545352315367109260475 := rfl
  have hBridge23 : ((q11EdgeS004G021082F03LogY ^ 2) * q11EdgeS004G021082F03LogH4) = N3.frac (10948483086159671790795985411561976853198484) (1733410041256526861630436136959034126228415911875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1733410041256526861630436136959034126228415911875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12133870288795688031413052958713238883598911383125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1733410041256526861630436136959034126228415911875 + (10948483086159671790795985411561976853198484 : Int) * 7) * (12133870288795688031413052958713238883598911383125 : Int) = (1733486680638129979332971708856915060066388301263 : Int) * 7 * 1733410041256526861630436136959034126228415911875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G021082F03LogY ^ 2) * q11EdgeS004G021082F03LogH4)) = N3.frac (1733486680638129979332971708856915060066388301263) (12133870288795688031413052958713238883598911383125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12133870288795688031413052958713238883598911383125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12133870288795688031413052958713238883598911383125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1733486680638129979332971708856915060066388301263 : Int) * 12133870288795688031413052958713238883598911383125 = (1733486680638129979332971708856915060066388301263 : Int) * 12133870288795688031413052958713238883598911383125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G021082F03LogY ^ 2) * q11EdgeS004G021082F03LogH4)) = q11EdgeS004G021082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G021082F03LogY ^ 2) 3 2 q11EdgeS004G021082F03LogH4 q11EdgeS004G021082F03LogH3 q11EdgeS004G021082F03LogH4_exact hBridge32
theorem q11EdgeS004G021082F03LogH2_exact : hsum (q11EdgeS004G021082F03LogY ^ 2) 2 4 = q11EdgeS004G021082F03LogH2 := by
  have hBridge1 : q11EdgeS004G021082F03LogY = N3.frac (-8227639621) (1091283988155) := rfl
  have hInt2 : (1091283988155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1091283988155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1190900742803482180304025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-8227639621 : Int) * (-8227639621 : Int) * (1190900742803482180304025 : Int) = (67694053733049023641 : Int) * 1091283988155 * 1091283988155 := rfl
  have hBridge6 : (q11EdgeS004G021082F03LogY * q11EdgeS004G021082F03LogY) = N3.frac (67694053733049023641) (1190900742803482180304025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082F03LogY ^ 2) = (q11EdgeS004G021082F03LogY * q11EdgeS004G021082F03LogY) := pow_two q11EdgeS004G021082F03LogY
  have hBridge8 : (q11EdgeS004G021082F03LogY ^ 2) = N3.frac (67694053733049023641) (1190900742803482180304025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082F03LogH2 = N3.frac (2890164374742082185999000911381226722431891628246821371117070875868074208) (14450235140007887718178112985647668877173911795383420794076249245754578125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G021082F03LogH3 = N3.frac (1733486680638129979332971708856915060066388301263) (12133870288795688031413052958713238883598911383125) := rfl
  have hInt19 : (1190900742803482180304025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12133870288795688031413052958713238883598911383125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14450235140007887718178112985647668877173911795383420794076249245754578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (67694053733049023641 : Int) * (1733486680638129979332971708856915060066388301263 : Int) * (14450235140007887718178112985647668877173911795383420794076249245754578125 : Int) = (117346740504642363378314251692946997109269170137212301821026717158583 : Int) * 1190900742803482180304025 * 12133870288795688031413052958713238883598911383125 := rfl
  have hBridge23 : ((q11EdgeS004G021082F03LogY ^ 2) * q11EdgeS004G021082F03LogH3) = N3.frac (117346740504642363378314251692946997109269170137212301821026717158583) (14450235140007887718178112985647668877173911795383420794076249245754578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14450235140007887718178112985647668877173911795383420794076249245754578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14450235140007887718178112985647668877173911795383420794076249245754578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14450235140007887718178112985647668877173911795383420794076249245754578125 + (117346740504642363378314251692946997109269170137212301821026717158583 : Int) * 5) * (14450235140007887718178112985647668877173911795383420794076249245754578125 : Int) = (2890164374742082185999000911381226722431891628246821371117070875868074208 : Int) * 5 * 14450235140007887718178112985647668877173911795383420794076249245754578125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G021082F03LogY ^ 2) * q11EdgeS004G021082F03LogH3)) = N3.frac (2890164374742082185999000911381226722431891628246821371117070875868074208) (14450235140007887718178112985647668877173911795383420794076249245754578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14450235140007887718178112985647668877173911795383420794076249245754578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14450235140007887718178112985647668877173911795383420794076249245754578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2890164374742082185999000911381226722431891628246821371117070875868074208 : Int) * 14450235140007887718178112985647668877173911795383420794076249245754578125 = (2890164374742082185999000911381226722431891628246821371117070875868074208 : Int) * 14450235140007887718178112985647668877173911795383420794076249245754578125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G021082F03LogY ^ 2) * q11EdgeS004G021082F03LogH3)) = q11EdgeS004G021082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G021082F03LogY ^ 2) 2 3 q11EdgeS004G021082F03LogH3 q11EdgeS004G021082F03LogH2 q11EdgeS004G021082F03LogH3_exact hBridge32
theorem q11EdgeS004G021082F03LogH1_exact : hsum (q11EdgeS004G021082F03LogY ^ 2) 1 5 = q11EdgeS004G021082F03LogH1 := by
  have hBridge1 : q11EdgeS004G021082F03LogY = N3.frac (-8227639621) (1091283988155) := rfl
  have hInt2 : (1091283988155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1091283988155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1190900742803482180304025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-8227639621 : Int) * (-8227639621 : Int) * (1190900742803482180304025 : Int) = (67694053733049023641 : Int) * 1091283988155 * 1091283988155 := rfl
  have hBridge6 : (q11EdgeS004G021082F03LogY * q11EdgeS004G021082F03LogY) = N3.frac (67694053733049023641) (1190900742803482180304025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082F03LogY ^ 2) = (q11EdgeS004G021082F03LogY * q11EdgeS004G021082F03LogY) := pow_two q11EdgeS004G021082F03LogY
  have hBridge8 : (q11EdgeS004G021082F03LogY ^ 2) = N3.frac (67694053733049023641) (1190900742803482180304025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082F03LogH1 = N3.frac (5736460900915939069756021797548456745613348438833070825637124265947477463586422041462446705835703) (17208795761920373805630377222205518129910316921976047417028817840419227776080744603795848114453125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G021082F03LogH2 = N3.frac (2890164374742082185999000911381226722431891628246821371117070875868074208) (14450235140007887718178112985647668877173911795383420794076249245754578125) := rfl
  have hInt19 : (1190900742803482180304025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14450235140007887718178112985647668877173911795383420794076249245754578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17208795761920373805630377222205518129910316921976047417028817840419227776080744603795848114453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (67694053733049023641 : Int) * (2890164374742082185999000911381226722431891628246821371117070875868074208 : Int) * (17208795761920373805630377222205518129910316921976047417028817840419227776080744603795848114453125 : Int) = (195646942481134545896056813284035643242798174388353294184985807734871559507173530497334351328 : Int) * 1190900742803482180304025 * 14450235140007887718178112985647668877173911795383420794076249245754578125 := rfl
  have hBridge23 : ((q11EdgeS004G021082F03LogY ^ 2) * q11EdgeS004G021082F03LogH2) = N3.frac (195646942481134545896056813284035643242798174388353294184985807734871559507173530497334351328) (17208795761920373805630377222205518129910316921976047417028817840419227776080744603795848114453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17208795761920373805630377222205518129910316921976047417028817840419227776080744603795848114453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17208795761920373805630377222205518129910316921976047417028817840419227776080744603795848114453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17208795761920373805630377222205518129910316921976047417028817840419227776080744603795848114453125 + (195646942481134545896056813284035643242798174388353294184985807734871559507173530497334351328 : Int) * 3) * (17208795761920373805630377222205518129910316921976047417028817840419227776080744603795848114453125 : Int) = (5736460900915939069756021797548456745613348438833070825637124265947477463586422041462446705835703 : Int) * 3 * 17208795761920373805630377222205518129910316921976047417028817840419227776080744603795848114453125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G021082F03LogY ^ 2) * q11EdgeS004G021082F03LogH2)) = N3.frac (5736460900915939069756021797548456745613348438833070825637124265947477463586422041462446705835703) (17208795761920373805630377222205518129910316921976047417028817840419227776080744603795848114453125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17208795761920373805630377222205518129910316921976047417028817840419227776080744603795848114453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17208795761920373805630377222205518129910316921976047417028817840419227776080744603795848114453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5736460900915939069756021797548456745613348438833070825637124265947477463586422041462446705835703 : Int) * 17208795761920373805630377222205518129910316921976047417028817840419227776080744603795848114453125 = (5736460900915939069756021797548456745613348438833070825637124265947477463586422041462446705835703 : Int) * 17208795761920373805630377222205518129910316921976047417028817840419227776080744603795848114453125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G021082F03LogY ^ 2) * q11EdgeS004G021082F03LogH2)) = q11EdgeS004G021082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G021082F03LogY ^ 2) 1 4 q11EdgeS004G021082F03LogH2 q11EdgeS004G021082F03LogH1 q11EdgeS004G021082F03LogH2_exact hBridge32
theorem q11EdgeS004G021082F03LogH0_exact : hsum (q11EdgeS004G021082F03LogY ^ 2) 0 6 = q11EdgeS004G021082F03LogH0 := by
  have hBridge1 : q11EdgeS004G021082F03LogY = N3.frac (-8227639621) (1091283988155) := rfl
  have hInt2 : (1091283988155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1091283988155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1190900742803482180304025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-8227639621 : Int) * (-8227639621 : Int) * (1190900742803482180304025 : Int) = (67694053733049023641 : Int) * 1091283988155 * 1091283988155 := rfl
  have hBridge6 : (q11EdgeS004G021082F03LogY * q11EdgeS004G021082F03LogY) = N3.frac (67694053733049023641) (1190900742803482180304025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082F03LogY ^ 2) = (q11EdgeS004G021082F03LogY * q11EdgeS004G021082F03LogY) := pow_two q11EdgeS004G021082F03LogY
  have hBridge8 : (q11EdgeS004G021082F03LogY ^ 2) = N3.frac (67694053733049023641) (1190900742803482180304025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082F03LogH0 = N3.frac (20494355979916853387627531110159415526453237333378812288110397937586489177136240303950559795798133308903123223630220182748) (20493967655624389249237027074945083828381458365867328269572991190159547446806688191948335790925600182837469105809111328125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G021082F03LogH1 = N3.frac (5736460900915939069756021797548456745613348438833070825637124265947477463586422041462446705835703) (17208795761920373805630377222205518129910316921976047417028817840419227776080744603795848114453125) := rfl
  have hInt19 : (1190900742803482180304025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17208795761920373805630377222205518129910316921976047417028817840419227776080744603795848114453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (20493967655624389249237027074945083828381458365867328269572991190159547446806688191948335790925600182837469105809111328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (67694053733049023641 : Int) * (5736460900915939069756021797548456745613348438833070825637124265947477463586422041462446705835703 : Int) * (20493967655624389249237027074945083828381458365867328269572991190159547446806688191948335790925600182837469105809111328125 : Int) = (388324292464138390504035214331698071778967511484018537406747426941730329552112002224004872533126065654117821108854623 : Int) * 1190900742803482180304025 * 17208795761920373805630377222205518129910316921976047417028817840419227776080744603795848114453125 := rfl
  have hBridge23 : ((q11EdgeS004G021082F03LogY ^ 2) * q11EdgeS004G021082F03LogH1) = N3.frac (388324292464138390504035214331698071778967511484018537406747426941730329552112002224004872533126065654117821108854623) (20493967655624389249237027074945083828381458365867328269572991190159547446806688191948335790925600182837469105809111328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (20493967655624389249237027074945083828381458365867328269572991190159547446806688191948335790925600182837469105809111328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (20493967655624389249237027074945083828381458365867328269572991190159547446806688191948335790925600182837469105809111328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 20493967655624389249237027074945083828381458365867328269572991190159547446806688191948335790925600182837469105809111328125 + (388324292464138390504035214331698071778967511484018537406747426941730329552112002224004872533126065654117821108854623 : Int) * 1) * (20493967655624389249237027074945083828381458365867328269572991190159547446806688191948335790925600182837469105809111328125 : Int) = (20494355979916853387627531110159415526453237333378812288110397937586489177136240303950559795798133308903123223630220182748 : Int) * 1 * 20493967655624389249237027074945083828381458365867328269572991190159547446806688191948335790925600182837469105809111328125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G021082F03LogY ^ 2) * q11EdgeS004G021082F03LogH1)) = N3.frac (20494355979916853387627531110159415526453237333378812288110397937586489177136240303950559795798133308903123223630220182748) (20493967655624389249237027074945083828381458365867328269572991190159547446806688191948335790925600182837469105809111328125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20493967655624389249237027074945083828381458365867328269572991190159547446806688191948335790925600182837469105809111328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20493967655624389249237027074945083828381458365867328269572991190159547446806688191948335790925600182837469105809111328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (20494355979916853387627531110159415526453237333378812288110397937586489177136240303950559795798133308903123223630220182748 : Int) * 20493967655624389249237027074945083828381458365867328269572991190159547446806688191948335790925600182837469105809111328125 = (20494355979916853387627531110159415526453237333378812288110397937586489177136240303950559795798133308903123223630220182748 : Int) * 20493967655624389249237027074945083828381458365867328269572991190159547446806688191948335790925600182837469105809111328125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G021082F03LogY ^ 2) * q11EdgeS004G021082F03LogH1)) = q11EdgeS004G021082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G021082F03LogY ^ 2) 0 5 q11EdgeS004G021082F03LogH1 q11EdgeS004G021082F03LogH0 q11EdgeS004G021082F03LogH1_exact hBridge32
theorem q11EdgeS004G021082F03LogP0_exact : (q11EdgeS004G021082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G021082F03LogP0 := by
  have hBridge1 : q11EdgeS004G021082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G021082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G021082F03LogP1_exact : (q11EdgeS004G021082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G021082F03LogP1 := by
  have hBridge1 : q11EdgeS004G021082F03LogP1 = N3.frac (67694053733049023641) (1190900742803482180304025) := rfl
  have hBridge2 : q11EdgeS004G021082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G021082F03LogY = N3.frac (-8227639621) (1091283988155) := rfl
  have hInt4 : (1091283988155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1091283988155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1190900742803482180304025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-8227639621 : Int) * (-8227639621 : Int) * (1190900742803482180304025 : Int) = (67694053733049023641 : Int) * 1091283988155 * 1091283988155 := rfl
  have hBridge8 : (q11EdgeS004G021082F03LogY * q11EdgeS004G021082F03LogY) = N3.frac (67694053733049023641) (1190900742803482180304025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082F03LogY ^ 2) = (q11EdgeS004G021082F03LogY * q11EdgeS004G021082F03LogY) := pow_two q11EdgeS004G021082F03LogY
  have hBridge10 : (q11EdgeS004G021082F03LogY ^ 2) = N3.frac (67694053733049023641) (1190900742803482180304025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1190900742803482180304025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1190900742803482180304025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (67694053733049023641 : Int) * (1190900742803482180304025 : Int) = (67694053733049023641 : Int) * 1 * 1190900742803482180304025 := rfl
  have hBridge15 : (q11EdgeS004G021082F03LogP0 * (q11EdgeS004G021082F03LogY ^ 2)) = N3.frac (67694053733049023641) (1190900742803482180304025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1190900742803482180304025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1190900742803482180304025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (67694053733049023641 : Int) * 1190900742803482180304025 = (67694053733049023641 : Int) * 1190900742803482180304025 := rfl
  have hBridge19 : (q11EdgeS004G021082F03LogP0 * (q11EdgeS004G021082F03LogY ^ 2)) = q11EdgeS004G021082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082F03LogY ^ 2) 0 q11EdgeS004G021082F03LogP0 q11EdgeS004G021082F03LogP1 q11EdgeS004G021082F03LogP0_exact hBridge19
theorem q11EdgeS004G021082F03LogP2_exact : (q11EdgeS004G021082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G021082F03LogP2 := by
  have hBridge1 : q11EdgeS004G021082F03LogP2 = N3.frac (4582484910812928453265085007023376896881) (1418244579209885614061265930239209739641431200625) := rfl
  have hBridge2 : q11EdgeS004G021082F03LogP1 = N3.frac (67694053733049023641) (1190900742803482180304025) := rfl
  have hBridge3 : q11EdgeS004G021082F03LogY = N3.frac (-8227639621) (1091283988155) := rfl
  have hInt4 : (1091283988155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1091283988155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1190900742803482180304025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-8227639621 : Int) * (-8227639621 : Int) * (1190900742803482180304025 : Int) = (67694053733049023641 : Int) * 1091283988155 * 1091283988155 := rfl
  have hBridge8 : (q11EdgeS004G021082F03LogY * q11EdgeS004G021082F03LogY) = N3.frac (67694053733049023641) (1190900742803482180304025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082F03LogY ^ 2) = (q11EdgeS004G021082F03LogY * q11EdgeS004G021082F03LogY) := pow_two q11EdgeS004G021082F03LogY
  have hBridge10 : (q11EdgeS004G021082F03LogY ^ 2) = N3.frac (67694053733049023641) (1190900742803482180304025) := hBridge9.trans hBridge8
  have hInt11 : (1190900742803482180304025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1190900742803482180304025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1418244579209885614061265930239209739641431200625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (67694053733049023641 : Int) * (67694053733049023641 : Int) * (1418244579209885614061265930239209739641431200625 : Int) = (4582484910812928453265085007023376896881 : Int) * 1190900742803482180304025 * 1190900742803482180304025 := rfl
  have hBridge15 : (q11EdgeS004G021082F03LogP1 * (q11EdgeS004G021082F03LogY ^ 2)) = N3.frac (4582484910812928453265085007023376896881) (1418244579209885614061265930239209739641431200625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1418244579209885614061265930239209739641431200625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1418244579209885614061265930239209739641431200625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4582484910812928453265085007023376896881 : Int) * 1418244579209885614061265930239209739641431200625 = (4582484910812928453265085007023376896881 : Int) * 1418244579209885614061265930239209739641431200625 := rfl
  have hBridge19 : (q11EdgeS004G021082F03LogP1 * (q11EdgeS004G021082F03LogY ^ 2)) = q11EdgeS004G021082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082F03LogY ^ 2) 1 q11EdgeS004G021082F03LogP1 q11EdgeS004G021082F03LogP2 q11EdgeS004G021082F03LogP1_exact hBridge19
theorem q11EdgeS004G021082F03LogP3_exact : (q11EdgeS004G021082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G021082F03LogP3 := by
  have hBridge1 : q11EdgeS004G021082F03LogP3 = N3.frac (310206979783456741521566853780904710849792010614373388163721) (1688988522858064798228610608712065193435911768291568664242678483270015625) := rfl
  have hBridge2 : q11EdgeS004G021082F03LogP2 = N3.frac (4582484910812928453265085007023376896881) (1418244579209885614061265930239209739641431200625) := rfl
  have hBridge3 : q11EdgeS004G021082F03LogY = N3.frac (-8227639621) (1091283988155) := rfl
  have hInt4 : (1091283988155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1091283988155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1190900742803482180304025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-8227639621 : Int) * (-8227639621 : Int) * (1190900742803482180304025 : Int) = (67694053733049023641 : Int) * 1091283988155 * 1091283988155 := rfl
  have hBridge8 : (q11EdgeS004G021082F03LogY * q11EdgeS004G021082F03LogY) = N3.frac (67694053733049023641) (1190900742803482180304025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082F03LogY ^ 2) = (q11EdgeS004G021082F03LogY * q11EdgeS004G021082F03LogY) := pow_two q11EdgeS004G021082F03LogY
  have hBridge10 : (q11EdgeS004G021082F03LogY ^ 2) = N3.frac (67694053733049023641) (1190900742803482180304025) := hBridge9.trans hBridge8
  have hInt11 : (1418244579209885614061265930239209739641431200625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1190900742803482180304025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1688988522858064798228610608712065193435911768291568664242678483270015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4582484910812928453265085007023376896881 : Int) * (67694053733049023641 : Int) * (1688988522858064798228610608712065193435911768291568664242678483270015625 : Int) = (310206979783456741521566853780904710849792010614373388163721 : Int) * 1418244579209885614061265930239209739641431200625 * 1190900742803482180304025 := rfl
  have hBridge15 : (q11EdgeS004G021082F03LogP2 * (q11EdgeS004G021082F03LogY ^ 2)) = N3.frac (310206979783456741521566853780904710849792010614373388163721) (1688988522858064798228610608712065193435911768291568664242678483270015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1688988522858064798228610608712065193435911768291568664242678483270015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1688988522858064798228610608712065193435911768291568664242678483270015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (310206979783456741521566853780904710849792010614373388163721 : Int) * 1688988522858064798228610608712065193435911768291568664242678483270015625 = (310206979783456741521566853780904710849792010614373388163721 : Int) * 1688988522858064798228610608712065193435911768291568664242678483270015625 := rfl
  have hBridge19 : (q11EdgeS004G021082F03LogP2 * (q11EdgeS004G021082F03LogY ^ 2)) = q11EdgeS004G021082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082F03LogY ^ 2) 2 q11EdgeS004G021082F03LogP2 q11EdgeS004G021082F03LogP3 q11EdgeS004G021082F03LogP2_exact hBridge19
theorem q11EdgeS004G021082F03LogP4_exact : (q11EdgeS004G021082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G021082F03LogP4 := by
  have hBridge1 : q11EdgeS004G021082F03LogP4 = N3.frac (20999167957828172840654637219231700792815903023603407488933222805641784907528161) (2011417686458225509749005129868177443755751328542654892899472215113935714087359758885229000390625) := rfl
  have hBridge2 : q11EdgeS004G021082F03LogP3 = N3.frac (310206979783456741521566853780904710849792010614373388163721) (1688988522858064798228610608712065193435911768291568664242678483270015625) := rfl
  have hBridge3 : q11EdgeS004G021082F03LogY = N3.frac (-8227639621) (1091283988155) := rfl
  have hInt4 : (1091283988155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1091283988155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1190900742803482180304025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-8227639621 : Int) * (-8227639621 : Int) * (1190900742803482180304025 : Int) = (67694053733049023641 : Int) * 1091283988155 * 1091283988155 := rfl
  have hBridge8 : (q11EdgeS004G021082F03LogY * q11EdgeS004G021082F03LogY) = N3.frac (67694053733049023641) (1190900742803482180304025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082F03LogY ^ 2) = (q11EdgeS004G021082F03LogY * q11EdgeS004G021082F03LogY) := pow_two q11EdgeS004G021082F03LogY
  have hBridge10 : (q11EdgeS004G021082F03LogY ^ 2) = N3.frac (67694053733049023641) (1190900742803482180304025) := hBridge9.trans hBridge8
  have hInt11 : (1688988522858064798228610608712065193435911768291568664242678483270015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1190900742803482180304025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2011417686458225509749005129868177443755751328542654892899472215113935714087359758885229000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (310206979783456741521566853780904710849792010614373388163721 : Int) * (67694053733049023641 : Int) * (2011417686458225509749005129868177443755751328542654892899472215113935714087359758885229000390625 : Int) = (20999167957828172840654637219231700792815903023603407488933222805641784907528161 : Int) * 1688988522858064798228610608712065193435911768291568664242678483270015625 * 1190900742803482180304025 := rfl
  have hBridge15 : (q11EdgeS004G021082F03LogP3 * (q11EdgeS004G021082F03LogY ^ 2)) = N3.frac (20999167957828172840654637219231700792815903023603407488933222805641784907528161) (2011417686458225509749005129868177443755751328542654892899472215113935714087359758885229000390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2011417686458225509749005129868177443755751328542654892899472215113935714087359758885229000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2011417686458225509749005129868177443755751328542654892899472215113935714087359758885229000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (20999167957828172840654637219231700792815903023603407488933222805641784907528161 : Int) * 2011417686458225509749005129868177443755751328542654892899472215113935714087359758885229000390625 = (20999167957828172840654637219231700792815903023603407488933222805641784907528161 : Int) * 2011417686458225509749005129868177443755751328542654892899472215113935714087359758885229000390625 := rfl
  have hBridge19 : (q11EdgeS004G021082F03LogP3 * (q11EdgeS004G021082F03LogY ^ 2)) = q11EdgeS004G021082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082F03LogY ^ 2) 3 q11EdgeS004G021082F03LogP3 q11EdgeS004G021082F03LogP4 q11EdgeS004G021082F03LogP3_exact hBridge19
theorem q11EdgeS004G021082F03LogP5_exact : (q11EdgeS004G021082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G021082F03LogP5 := by
  have hBridge1 : q11EdgeS004G021082F03LogP5 = N3.frac (1421518804086541665927749530299318657585879292852212656046660135429090176868036562582580891762254201) (2395398816891162379780951216552022785135495133672804602937102866382284766509872645812143144393901320071911973406259765625) := rfl
  have hBridge2 : q11EdgeS004G021082F03LogP4 = N3.frac (20999167957828172840654637219231700792815903023603407488933222805641784907528161) (2011417686458225509749005129868177443755751328542654892899472215113935714087359758885229000390625) := rfl
  have hBridge3 : q11EdgeS004G021082F03LogY = N3.frac (-8227639621) (1091283988155) := rfl
  have hInt4 : (1091283988155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1091283988155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1190900742803482180304025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-8227639621 : Int) * (-8227639621 : Int) * (1190900742803482180304025 : Int) = (67694053733049023641 : Int) * 1091283988155 * 1091283988155 := rfl
  have hBridge8 : (q11EdgeS004G021082F03LogY * q11EdgeS004G021082F03LogY) = N3.frac (67694053733049023641) (1190900742803482180304025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082F03LogY ^ 2) = (q11EdgeS004G021082F03LogY * q11EdgeS004G021082F03LogY) := pow_two q11EdgeS004G021082F03LogY
  have hBridge10 : (q11EdgeS004G021082F03LogY ^ 2) = N3.frac (67694053733049023641) (1190900742803482180304025) := hBridge9.trans hBridge8
  have hInt11 : (2011417686458225509749005129868177443755751328542654892899472215113935714087359758885229000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1190900742803482180304025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2395398816891162379780951216552022785135495133672804602937102866382284766509872645812143144393901320071911973406259765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (20999167957828172840654637219231700792815903023603407488933222805641784907528161 : Int) * (67694053733049023641 : Int) * (2395398816891162379780951216552022785135495133672804602937102866382284766509872645812143144393901320071911973406259765625 : Int) = (1421518804086541665927749530299318657585879292852212656046660135429090176868036562582580891762254201 : Int) * 2011417686458225509749005129868177443755751328542654892899472215113935714087359758885229000390625 * 1190900742803482180304025 := rfl
  have hBridge15 : (q11EdgeS004G021082F03LogP4 * (q11EdgeS004G021082F03LogY ^ 2)) = N3.frac (1421518804086541665927749530299318657585879292852212656046660135429090176868036562582580891762254201) (2395398816891162379780951216552022785135495133672804602937102866382284766509872645812143144393901320071911973406259765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2395398816891162379780951216552022785135495133672804602937102866382284766509872645812143144393901320071911973406259765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2395398816891162379780951216552022785135495133672804602937102866382284766509872645812143144393901320071911973406259765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1421518804086541665927749530299318657585879292852212656046660135429090176868036562582580891762254201 : Int) * 2395398816891162379780951216552022785135495133672804602937102866382284766509872645812143144393901320071911973406259765625 = (1421518804086541665927749530299318657585879292852212656046660135429090176868036562582580891762254201 : Int) * 2395398816891162379780951216552022785135495133672804602937102866382284766509872645812143144393901320071911973406259765625 := rfl
  have hBridge19 : (q11EdgeS004G021082F03LogP4 * (q11EdgeS004G021082F03LogY ^ 2)) = q11EdgeS004G021082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082F03LogY ^ 2) 4 q11EdgeS004G021082F03LogP4 q11EdgeS004G021082F03LogP5 q11EdgeS004G021082F03LogP4_exact hBridge19
theorem q11EdgeS004G021082F03LogP6_exact : (q11EdgeS004G021082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G021082F03LogP6 := by
  have hBridge1 : q11EdgeS004G021082F03LogP6 = N3.frac (96228370306373939542982699951409572704819253332803818439487379302231575389935627815461253265592015422190194940300565841) (2852682230346267675417013698203328864880542769650900139492446540001802017464943660751202054386582897621122893318812460322985253595502187744140625) := rfl
  have hBridge2 : q11EdgeS004G021082F03LogP5 = N3.frac (1421518804086541665927749530299318657585879292852212656046660135429090176868036562582580891762254201) (2395398816891162379780951216552022785135495133672804602937102866382284766509872645812143144393901320071911973406259765625) := rfl
  have hBridge3 : q11EdgeS004G021082F03LogY = N3.frac (-8227639621) (1091283988155) := rfl
  have hInt4 : (1091283988155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1091283988155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1190900742803482180304025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-8227639621 : Int) * (-8227639621 : Int) * (1190900742803482180304025 : Int) = (67694053733049023641 : Int) * 1091283988155 * 1091283988155 := rfl
  have hBridge8 : (q11EdgeS004G021082F03LogY * q11EdgeS004G021082F03LogY) = N3.frac (67694053733049023641) (1190900742803482180304025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082F03LogY ^ 2) = (q11EdgeS004G021082F03LogY * q11EdgeS004G021082F03LogY) := pow_two q11EdgeS004G021082F03LogY
  have hBridge10 : (q11EdgeS004G021082F03LogY ^ 2) = N3.frac (67694053733049023641) (1190900742803482180304025) := hBridge9.trans hBridge8
  have hInt11 : (2395398816891162379780951216552022785135495133672804602937102866382284766509872645812143144393901320071911973406259765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1190900742803482180304025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2852682230346267675417013698203328864880542769650900139492446540001802017464943660751202054386582897621122893318812460322985253595502187744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1421518804086541665927749530299318657585879292852212656046660135429090176868036562582580891762254201 : Int) * (67694053733049023641 : Int) * (2852682230346267675417013698203328864880542769650900139492446540001802017464943660751202054386582897621122893318812460322985253595502187744140625 : Int) = (96228370306373939542982699951409572704819253332803818439487379302231575389935627815461253265592015422190194940300565841 : Int) * 2395398816891162379780951216552022785135495133672804602937102866382284766509872645812143144393901320071911973406259765625 * 1190900742803482180304025 := rfl
  have hBridge15 : (q11EdgeS004G021082F03LogP5 * (q11EdgeS004G021082F03LogY ^ 2)) = N3.frac (96228370306373939542982699951409572704819253332803818439487379302231575389935627815461253265592015422190194940300565841) (2852682230346267675417013698203328864880542769650900139492446540001802017464943660751202054386582897621122893318812460322985253595502187744140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2852682230346267675417013698203328864880542769650900139492446540001802017464943660751202054386582897621122893318812460322985253595502187744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2852682230346267675417013698203328864880542769650900139492446540001802017464943660751202054386582897621122893318812460322985253595502187744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (96228370306373939542982699951409572704819253332803818439487379302231575389935627815461253265592015422190194940300565841 : Int) * 2852682230346267675417013698203328864880542769650900139492446540001802017464943660751202054386582897621122893318812460322985253595502187744140625 = (96228370306373939542982699951409572704819253332803818439487379302231575389935627815461253265592015422190194940300565841 : Int) * 2852682230346267675417013698203328864880542769650900139492446540001802017464943660751202054386582897621122893318812460322985253595502187744140625 := rfl
  have hBridge19 : (q11EdgeS004G021082F03LogP5 * (q11EdgeS004G021082F03LogY ^ 2)) = q11EdgeS004G021082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082F03LogY ^ 2) 5 q11EdgeS004G021082F03LogP5 q11EdgeS004G021082F03LogP6 q11EdgeS004G021082F03LogP5_exact hBridge19
def q11EdgeS004G021082F03LogPositive : QI := ⟨((3794037267407 : Rat) / 1099511627776), ((3794037267409 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G021082F03LogPositive_exact : logPos q11EdgeS004G021082F03LogArgument q11EdgeS004G021082F03LogK = q11EdgeS004G021082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G021082F03LogArgument q11EdgeS004G021082F03LogK q11EdgeS004G021082F03LogDown q11EdgeS004G021082F03LogUp q11EdgeS004G021082F03LogY q11EdgeS004G021082F03LogH0 q11EdgeS004G021082F03LogP6 q11EdgeS004G021082F03LogPositive
    q11EdgeS004G021082F03LogDown_exact q11EdgeS004G021082F03LogUp_exact q11EdgeS004G021082F03LogY_exact q11EdgeS004G021082F03LogH0_exact q11EdgeS004G021082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G021082F03LogDown = N3.frac (541528174267) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G021082F03LogUp = N3.frac (1083056348535) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G021082F03LogY = N3.frac (-8227639621) (1091283988155) := rfl
  have hBridge7 : q11EdgeS004G021082F03LogH0 = N3.frac (20494355979916853387627531110159415526453237333378812288110397937586489177136240303950559795798133308903123223630220182748) (20493967655624389249237027074945083828381458365867328269572991190159547446806688191948335790925600182837469105809111328125) := rfl
  have hBridge8 : q11EdgeS004G021082F03LogP6 = N3.frac (96228370306373939542982699951409572704819253332803818439487379302231575389935627815461253265592015422190194940300565841) (2852682230346267675417013698203328864880542769650900139492446540001802017464943660751202054386582897621122893318812460322985253595502187744140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (541528174267 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 541528174266 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G021082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1091283988155 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1091283988154 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-8227639621 : Int) * 1 < (0 : Int) * 1091283988155 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8227639620 rfl
  have hBridge16 : q11EdgeS004G021082F03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G021082F03LogY) = N3.frac (8227639621) (1091283988155) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-8227639621) (1091283988155))
  have hInt18 : (1091283988155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (20493967655624389249237027074945083828381458365867328269572991190159547446806688191948335790925600182837469105809111328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22364738756349359116593489197241785157846913464158787119634188764869990928501150409436926041636415226413870469953968688292638818359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-8227639621 : Int) * (20494355979916853387627531110159415526453237333378812288110397937586489177136240303950559795798133308903123223630220182748 : Int) * (22364738756349359116593489197241785157846913464158787119634188764869990928501150409436926041636415226413870469953968688292638818359375 : Int) = (-168620175267242183217692346152357722811649229087823901783578777293363283468093818039760708601038390930171168685385243028531305458508 : Int) * 1091283988155 * 20493967655624389249237027074945083828381458365867328269572991190159547446806688191948335790925600182837469105809111328125 := rfl
  have hBridge22 : (q11EdgeS004G021082F03LogY * q11EdgeS004G021082F03LogH0) = N3.frac (-168620175267242183217692346152357722811649229087823901783578777293363283468093818039760708601038390930171168685385243028531305458508) (22364738756349359116593489197241785157846913464158787119634188764869990928501150409436926041636415226413870469953968688292638818359375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (22364738756349359116593489197241785157846913464158787119634188764869990928501150409436926041636415226413870469953968688292638818359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (22364738756349359116593489197241785157846913464158787119634188764869990928501150409436926041636415226413870469953968688292638818359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-168620175267242183217692346152357722811649229087823901783578777293363283468093818039760708601038390930171168685385243028531305458508 : Int) * (22364738756349359116593489197241785157846913464158787119634188764869990928501150409436926041636415226413870469953968688292638818359375 : Int) = (-337240350534484366435384692304715445623298458175647803567157554586726566936187636079521417202076781860342337370770486057062610917016 : Int) * 1 * 22364738756349359116593489197241785157846913464158787119634188764869990928501150409436926041636415226413870469953968688292638818359375 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G021082F03LogY * q11EdgeS004G021082F03LogH0)) = N3.frac (-337240350534484366435384692304715445623298458175647803567157554586726566936187636079521417202076781860342337370770486057062610917016) (22364738756349359116593489197241785157846913464158787119634188764869990928501150409436926041636415226413870469953968688292638818359375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1091283988155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2852682230346267675417013698203328864880542769650900139492446540001802017464943660751202054386582897621122893318812460322985253595502187744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3113086441271175355448239761315594281763867831325683801310962877671297246505868681006957121121219396638495053190326265589775046958953680611453343983154296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8227639621 : Int) * (96228370306373939542982699951409572704819253332803818439487379302231575389935627815461253265592015422190194940300565841 : Int) * (3113086441271175355448239761315594281763867831325683801310962877671297246505868681006957121121219396638495053190326265589775046958953680611453343983154296875 : Int) = (791732352196982133825703094637772175184851026364612995612816752876495843395482896053998683758300502108855090488530665162130786261 : Int) * 1091283988155 * 2852682230346267675417013698203328864880542769650900139492446540001802017464943660751202054386582897621122893318812460322985253595502187744140625 := rfl
  have hBridge32 : ((-q11EdgeS004G021082F03LogY) * q11EdgeS004G021082F03LogP6) = N3.frac (791732352196982133825703094637772175184851026364612995612816752876495843395482896053998683758300502108855090488530665162130786261) (3113086441271175355448239761315594281763867831325683801310962877671297246505868681006957121121219396638495053190326265589775046958953680611453343983154296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1091283988155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1091283988155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1190900742803482180304025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-8227639621 : Int) * (-8227639621 : Int) * (1190900742803482180304025 : Int) = (67694053733049023641 : Int) * 1091283988155 * 1091283988155 := rfl
  have hBridge37 : (q11EdgeS004G021082F03LogY * q11EdgeS004G021082F03LogY) = N3.frac (67694053733049023641) (1190900742803482180304025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G021082F03LogY ^ 2) = (q11EdgeS004G021082F03LogY * q11EdgeS004G021082F03LogY) := pow_two q11EdgeS004G021082F03LogY
  have hBridge39 : (q11EdgeS004G021082F03LogY ^ 2) = N3.frac (67694053733049023641) (1190900742803482180304025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1190900742803482180304025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1190900742803482180304025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1190900742803482180304025 - (67694053733049023641 : Int) * 1) * (1190900742803482180304025 : Int) = (1190833048749749131280384 : Int) * 1 * 1190900742803482180304025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G021082F03LogY ^ 2)) = N3.frac (1190833048749749131280384) (1190900742803482180304025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3113086441271175355448239761315594281763867831325683801310962877671297246505868681006957121121219396638495053190326265589775046958953680611453343983154296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1190900742803482180304025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3112909484927748326128669062768272313301971347374321844276118030261651824402586205267848793681359347605532106206060559445729241913452213970980044800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1190833048749749131280384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (791732352196982133825703094637772175184851026364612995612816752876495843395482896053998683758300502108855090488530665162130786261 : Int) * 1190900742803482180304025 * (3112909484927748326128669062768272313301971347374321844276118030261651824402586205267848793681359347605532106206060559445729241913452213970980044800000000000 : Int) = (791732352196982133825703094637772175184851026364612995612816752876495843395482896053998683758300502108855090488530665162130786261 : Int) * 3113086441271175355448239761315594281763867831325683801310962877671297246505868681006957121121219396638495053190326265589775046958953680611453343983154296875 * (1190833048749749131280384 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G021082F03LogY) * q11EdgeS004G021082F03LogP6) / ((1 : Rat) - (q11EdgeS004G021082F03LogY ^ 2))) = N3.frac (791732352196982133825703094637772175184851026364612995612816752876495843395482896053998683758300502108855090488530665162130786261) (3112909484927748326128669062768272313301971347374321844276118030261651824402586205267848793681359347605532106206060559445729241913452213970980044800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3112909484927748326128669062768272313301971347374321844276118030261651824402586205267848793681359347605532106206060559445729241913452213970980044800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1556454742463874163064334531384136156650985673687160922138059015130825912201293102633924396840679673802766053103030279722864620956726106985490022400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (791732352196982133825703094637772175184851026364612995612816752876495843395482896053998683758300502108855090488530665162130786261 : Int) * (1556454742463874163064334531384136156650985673687160922138059015130825912201293102633924396840679673802766053103030279722864620956726106985490022400000000000 : Int) = (791732352196982133825703094637772175184851026364612995612816752876495843395482896053998683758300502108855090488530665162130786261 : Int) * 1 * 3112909484927748326128669062768272313301971347374321844276118030261651824402586205267848793681359347605532106206060559445729241913452213970980044800000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G021082F03LogY) * q11EdgeS004G021082F03LogP6) / ((1 : Rat) - (q11EdgeS004G021082F03LogY ^ 2)))) = N3.frac (791732352196982133825703094637772175184851026364612995612816752876495843395482896053998683758300502108855090488530665162130786261) (1556454742463874163064334531384136156650985673687160922138059015130825912201293102633924396840679673802766053103030279722864620956726106985490022400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS004G021082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS004G021082F03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G021082F03LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G021082F03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1083056348535 : Int) * 549755813888 - (541528174267 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS004G021082F03LogUp - q11EdgeS004G021082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1083056348534 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (541528174267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (1083056348534 : Int) = (1 : Int) * 1099511627776 * (541528174267 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G021082F03LogUp - q11EdgeS004G021082F03LogDown) / q11EdgeS004G021082F03LogDown) = N3.frac (1) (1083056348534) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (22364738756349359116593489197241785157846913464158787119634188764869990928501150409436926041636415226413870469953968688292638818359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1556454742463874163064334531384136156650985673687160922138059015130825912201293102633924396840679673802766053103030279722864620956726106985490022400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (23969403033943662111190751783315696812425179374782278200926108833014719047899913780562435711346466976562597217786666307732115162733582047576546344960000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-337240350534484366435384692304715445623298458175647803567157554586726566936187636079521417202076781860342337370770486057062610917016 : Int) * 1556454742463874163064334531384136156650985673687160922138059015130825912201293102633924396840679673802766053103030279722864620956726106985490022400000000000 - (791732352196982133825703094637772175184851026364612995612816752876495843395482896053998683758300502108855090488530665162130786261 : Int) * 22364738756349359116593489197241785157846913464158787119634188764869990928501150409436926041636415226413870469953968688292638818359375) * (23969403033943662111190751783315696812425179374782278200926108833014719047899913780562435711346466976562597217786666307732115162733582047576546344960000000000 : Int) = (-361437259309572696332867909504516513603672072115494128477263881814260305659688332524858406875923158993840364045060555985860566651788586852886015488021461149 : Int) * 22364738756349359116593489197241785157846913464158787119634188764869990928501150409436926041636415226413870469953968688292638818359375 * 1556454742463874163064334531384136156650985673687160922138059015130825912201293102633924396840679673802766053103030279722864620956726106985490022400000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G021082F03LogY * q11EdgeS004G021082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G021082F03LogY) * q11EdgeS004G021082F03LogP6) / ((1 : Rat) - (q11EdgeS004G021082F03LogY ^ 2))))) = N3.frac (-361437259309572696332867909504516513603672072115494128477263881814260305659688332524858406875923158993840364045060555985860566651788586852886015488021461149) (23969403033943662111190751783315696812425179374782278200926108833014719047899913780562435711346466976562597217786666307732115162733582047576546344960000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G021082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (23969403033943662111190751783315696812425179374782278200926108833014719047899913780562435711346466976562597217786666307732115162733582047576546344960000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (234076201503356075304597185383942351683839642331858185555919031572409365702147595513305036243617841567994113454947913161446437136070137183364710400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-361437259309572696332867909504516513603672072115494128477263881814260305659688332524858406875923158993840364045060555985860566651788586852886015488021461149 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 23969403033943662111190751783315696812425179374782278200926108833014719047899913780562435711346466976562597217786666307732115162733582047576546344960000000000) * (234076201503356075304597185383942351683839642331858185555919031572409365702147595513305036243617841567994113454947913161446437136070137183364710400000000000000000000 : Int) = (807716634805719430193384027997126365144742188477918852462213980656256613860762506588215835536160559601845226125819212294485054137385446022971906114147098568899786059 : Int) * 23969403033943662111190751783315696812425179374782278200926108833014719047899913780562435711346466976562597217786666307732115162733582047576546344960000000000 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G021082F03LogY * q11EdgeS004G021082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G021082F03LogY) * q11EdgeS004G021082F03LogP6) / ((1 : Rat) - (q11EdgeS004G021082F03LogY ^ 2))))) + ((q11EdgeS004G021082F03LogK : Rat) * L2.lo)) = N3.frac (807716634805719430193384027997126365144742188477918852462213980656256613860762506588215835536160559601845226125819212294485054137385446022971906114147098568899786059) (234076201503356075304597185383942351683839642331858185555919031572409365702147595513305036243617841567994113454947913161446437136070137183364710400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (22364738756349359116593489197241785157846913464158787119634188764869990928501150409436926041636415226413870469953968688292638818359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1556454742463874163064334531384136156650985673687160922138059015130825912201293102633924396840679673802766053103030279722864620956726106985490022400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (119847015169718310555953758916578484062125896873911391004630544165073595239499568902812178556732334882812986088933331538660575813667910237882731724800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-337240350534484366435384692304715445623298458175647803567157554586726566936187636079521417202076781860342337370770486057062610917016 : Int) * 1556454742463874163064334531384136156650985673687160922138059015130825912201293102633924396840679673802766053103030279722864620956726106985490022400000000000 + (791732352196982133825703094637772175184851026364612995612816752876495843395482896053998683758300502108855090488530665162130786261 : Int) * 22364738756349359116593489197241785157846913464158787119634188764869990928501150409436926041636415226413870469953968688292638818359375) * (119847015169718310555953758916578484062125896873911391004630544165073595239499568902812178556732334882812986088933331538660575813667910237882731724800000000000 : Int) = (-1807186296547863481664339425595800329683111751419194068169404430604243468148040338250512091399255912064835827909505481151025508495258999030707642471966221551 : Int) * 22364738756349359116593489197241785157846913464158787119634188764869990928501150409436926041636415226413870469953968688292638818359375 * 1556454742463874163064334531384136156650985673687160922138059015130825912201293102633924396840679673802766053103030279722864620956726106985490022400000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G021082F03LogY * q11EdgeS004G021082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G021082F03LogY) * q11EdgeS004G021082F03LogP6) / ((1 : Rat) - (q11EdgeS004G021082F03LogY ^ 2))))) = N3.frac (-1807186296547863481664339425595800329683111751419194068169404430604243468148040338250512091399255912064835827909505481151025508495258999030707642471966221551) (119847015169718310555953758916578484062125896873911391004630544165073595239499568902812178556732334882812986088933331538660575813667910237882731724800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (119847015169718310555953758916578484062125896873911391004630544165073595239499568902812178556732334882812986088933331538660575813667910237882731724800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1083056348534 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (119847015169718310555953758916578484062125896873911391004630544165073595239499568902812178556732334882812986088933331538660575813667910237882731724800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1807186296547863481664339425595800329683111751419194068169404430604243468148040338250512091399255912064835827909505481151025508495258999030707642471966221551 : Int) * 1083056348534 + (1 : Int) * 119847015169718310555953758916578484062125896873911391004630544165073595239499568902812178556732334882812986088933331538660575813667910237882731724800000000000) * (119847015169718310555953758916578484062125896873911391004630544165073595239499568902812178556732334882812986088933331538660575813667910237882731724800000000000 : Int) = (-1807186296437207175247835375956509912626069211141626552018628554832250646124684792321864150565697196658449621255922622749349730540107112154350215271966221551 : Int) * 119847015169718310555953758916578484062125896873911391004630544165073595239499568902812178556732334882812986088933331538660575813667910237882731724800000000000 * 1083056348534 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G021082F03LogY * q11EdgeS004G021082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G021082F03LogY) * q11EdgeS004G021082F03LogP6) / ((1 : Rat) - (q11EdgeS004G021082F03LogY ^ 2))))) + ((q11EdgeS004G021082F03LogUp - q11EdgeS004G021082F03LogDown) / q11EdgeS004G021082F03LogDown)) = N3.frac (-1807186296437207175247835375956509912626069211141626552018628554832250646124684792321864150565697196658449621255922622749349730540107112154350215271966221551) (119847015169718310555953758916578484062125896873911391004630544165073595239499568902812178556732334882812986088933331538660575813667910237882731724800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G021082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (119847015169718310555953758916578484062125896873911391004630544165073595239499568902812178556732334882812986088933331538660575813667910237882731724800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (234076201503356075304597185383942351683839642331858185555919031572409365702147595513305036243617841567994113454947913161446437136070137183364710400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1807186296437207175247835375956509912626069211141626552018628554832250646124684792321864150565697196658449621255922622749349730540107112154350215271966221551 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 119847015169718310555953758916578484062125896873911391004630544165073595239499568902812178556732334882812986088933331538660575813667910237882731724800000000000) * (234076201503356075304597185383942351683839642331858185555919031572409365702147595513305036243617841567994113454947913161446437136070137183364710400000000000000000000 : Int) = (807716634805935555793024143714733131176328243056080447209632575067601551042787720633387311825245357341737439195649372121817120608407911803837888030624599809883015861 : Int) * 119847015169718310555953758916578484062125896873911391004630544165073595239499568902812178556732334882812986088933331538660575813667910237882731724800000000000 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G021082F03LogY * q11EdgeS004G021082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G021082F03LogY) * q11EdgeS004G021082F03LogP6) / ((1 : Rat) - (q11EdgeS004G021082F03LogY ^ 2))))) + ((q11EdgeS004G021082F03LogUp - q11EdgeS004G021082F03LogDown) / q11EdgeS004G021082F03LogDown)) + ((q11EdgeS004G021082F03LogK : Rat) * L2.hi)) = N3.frac (807716634805935555793024143714733131176328243056080447209632575067601551042787720633387311825245357341737439195649372121817120608407911803837888030624599809883015861) (234076201503356075304597185383942351683839642331858185555919031572409365702147595513305036243617841567994113454947913161446437136070137183364710400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (234076201503356075304597185383942351683839642331858185555919031572409365702147595513305036243617841567994113454947913161446437136070137183364710400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3794037267407 : Int) * 234076201503356075304597185383942351683839642331858185555919031572409365702147595513305036243617841567994113454947913161446437136070137183364710400000000000000000000 ≤ (807716634805719430193384027997126365144742188477918852462213980656256613860762506588215835536160559601845226125819212294485054137385446022971906114147098568899786059 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 186118918312854670043926671289291706873677516342679662655497921062656282663744248996871030892068627942172036832002966968604979580956436791409276598523859149241974784 rfl
  have hInt115 : (807716634805719430193384027997126365144742188477918852462213980656256613860762506588215835536160559601845226125819212294485054137385446022971906114147098568899786059 : Int) * 1099511627776 < ((3794037267407 : Int)+1) * 234076201503356075304597185383942351683839642331858185555919031572409365702147595513305036243617841567994113454947913161446437136070137183364710400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 47957283190501405260670514094650644810162125989178522900421110509753083038403346516434005351549213625822076622944946192841457555113700391955433801476140850758025215 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G021082F03LogY * q11EdgeS004G021082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G021082F03LogY) * q11EdgeS004G021082F03LogP6) / ((1 : Rat) - (q11EdgeS004G021082F03LogY ^ 2))))) + ((q11EdgeS004G021082F03LogK : Rat) * L2.lo))) = N3.frac (3794037267407) 1099511627776 := root129_rdn_cert (3794037267407 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (234076201503356075304597185383942351683839642331858185555919031572409365702147595513305036243617841567994113454947913161446437136070137183364710400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3794037267409 : Int)-1) * 234076201503356075304597185383942351683839642331858185555919031572409365702147595513305036243617841567994113454947913161446437136070137183364710400000000000000000000 < (807716634805935555793024143714733131176328243056080447209632575067601551042787720633387311825245357341737439195649372121817120608407911803837888030624599809883015861 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 189675326673866307194147148365716055445869936313091792367387291915256420042904141140179898933063829570158910985178554642901828230100991498802031753054901464136155135 rfl
  have hInt119 : (807716634805935555793024143714733131176328243056080447209632575067601551042787720633387311825245357341737439195649372121817120608407911803837888030624599809883015861 : Int) * 1099511627776 ≤ (3794037267409 : Int) * 234076201503356075304597185383942351683839642331858185555919031572409365702147595513305036243617841567994113454947913161446437136070137183364710400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44400874829489768110450037018226296237969706018766393188531739657152945659243454373125137310554011997835202469769358518544608905969145684562678646945098535863844864 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G021082F03LogY * q11EdgeS004G021082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G021082F03LogY) * q11EdgeS004G021082F03LogP6) / ((1 : Rat) - (q11EdgeS004G021082F03LogY ^ 2))))) + ((q11EdgeS004G021082F03LogUp - q11EdgeS004G021082F03LogDown) / q11EdgeS004G021082F03LogDown)) + ((q11EdgeS004G021082F03LogK : Rat) * L2.hi))) = N3.frac (3794037267409) 1099511627776 := root129_rup_cert (3794037267409 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G021082F03LogPositive.lo = N3.frac (3794037267407) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G021082F03LogPositive.hi = N3.frac (3794037267409) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3794037267407 : Int) * 1099511627776 = (3794037267407 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G021082F03LogY * q11EdgeS004G021082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G021082F03LogY) * q11EdgeS004G021082F03LogP6) / ((1 : Rat) - (q11EdgeS004G021082F03LogY ^ 2))))) + ((q11EdgeS004G021082F03LogK : Rat) * L2.lo))) = q11EdgeS004G021082F03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3794037267409 : Int) * 1099511627776 = (3794037267409 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G021082F03LogY * q11EdgeS004G021082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G021082F03LogY) * q11EdgeS004G021082F03LogP6) / ((1 : Rat) - (q11EdgeS004G021082F03LogY ^ 2))))) + ((q11EdgeS004G021082F03LogUp - q11EdgeS004G021082F03LogDown) / q11EdgeS004G021082F03LogDown)) + ((q11EdgeS004G021082F03LogK : Rat) * L2.hi))) = q11EdgeS004G021082F03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G021082F03LogValue : QI := ⟨((3794037267407 : Rat) / 1099511627776), ((3794037267409 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G021082F03LogValue_exact : logI q11EdgeS004G021082F03LogArgument = q11EdgeS004G021082F03LogValue := by
  refine q11LogI082_exact q11EdgeS004G021082F03LogArgument q11EdgeS004G021082F03LogK q11EdgeS004G021082F03LogPositive q11EdgeS004G021082F03LogValue q11EdgeS004G021082F03LogK_exact q11EdgeS004G021082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G021082F03LogArgument = N3.frac (65941731719417520191787809962971877061504521) (2091987782978873614109490186272388025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2091987782978873614109490186272388025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2091987782978873614109490186272388024999999 rfl
  have hInt7 : (0 : Int) * 2091987782978873614109490186272388025000000 < (65941731719417520191787809962971877061504521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65941731719417520191787809962971877061504520 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G021082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G021082F03LogPositive.lo = N3.frac (3794037267407) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G021082F03LogPositive.hi = N3.frac (3794037267409) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G021082F03LogValue.lo = N3.frac (3794037267407) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G021082F03LogValue.hi = N3.frac (3794037267409) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3794037267407 : Int) * 1099511627776 = (3794037267407 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G021082F03LogPositive.lo = q11EdgeS004G021082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3794037267409 : Int) * 1099511627776 = (3794037267409 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G021082F03LogPositive.hi = q11EdgeS004G021082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G021082F03AtanMagnitude : Rat := ((8040802085842909569789 : Rat) / 1134563147525000000000)
def q11EdgeS004G021082F03AtanReduced : Rat := ((1134563147525000000000 : Rat) / 8040802085842909569789)
def q11EdgeS004G021082F03AtanRatio : Rat := ((-3502549495742909569789 : Rat) / 33297771490896638279156)
def q11EdgeS004G021082F03AtanDown : Rat := ((-28914051339 : Rat) / 274877906944)
def q11EdgeS004G021082F03AtanUp : Rat := ((-115656205355 : Rat) / 1099511627776)
def q11EdgeS004G021082F03AtanIndex : Nat := 1
theorem q11EdgeS004G021082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G021082F03AtanArgument = q11EdgeS004G021082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS004G021082F03AtanArgument = N3.frac (8040802085842909569789) (1134563147525000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1134563147525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1134563147524999999999 rfl
  have hInt5 : (0 : Int) * 1134563147525000000000 ≤ (8040802085842909569789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8040802085842909569789 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G021082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G021082F03AtanMagnitude = N3.frac (8040802085842909569789) (1134563147525000000000) := rfl
  have hInt8 : (1134563147525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1134563147525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8040802085842909569789 : Int) * 1134563147525000000000 = (8040802085842909569789 : Int) * 1134563147525000000000 := rfl
  have hBridge11 : q11EdgeS004G021082F03AtanArgument = q11EdgeS004G021082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G021082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS004G021082F03AtanMagnitude = q11EdgeS004G021082F03AtanReduced := by
  have hBridge1 : q11EdgeS004G021082F03AtanMagnitude = N3.frac (8040802085842909569789) (1134563147525000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1134563147525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1134563147524999999999 rfl
  have hInt5 : (1 : Int) * 1134563147525000000000 < (8040802085842909569789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6906238938317909569788 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G021082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1134563147525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8040802085842909569789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8040802085842909569789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1134563147525000000000 * (8040802085842909569789 : Int) = (1134563147525000000000 : Int) * 1 * (8040802085842909569789 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G021082F03AtanMagnitude) = N3.frac (1134563147525000000000) (8040802085842909569789) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G021082F03AtanReduced = N3.frac (1134563147525000000000) (8040802085842909569789) := rfl
  have hInt14 : (8040802085842909569789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8040802085842909569789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1134563147525000000000 : Int) * 8040802085842909569789 = (1134563147525000000000 : Int) * 8040802085842909569789 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G021082F03AtanMagnitude) = q11EdgeS004G021082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G021082F03AtanIndex_exact : atIdx q11EdgeS004G021082F03AtanReduced = q11EdgeS004G021082F03AtanIndex := by
  have hBridge1 : q11EdgeS004G021082F03AtanReduced = N3.frac (1134563147525000000000) (8040802085842909569789) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (8040802085842909569789 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8040802085842909569788 rfl
  have hInt12 : (1 : Int) * 8040802085842909569789 ≤ (1134563147525000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1035703094357090430211 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G021082F03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8040802085842909569789 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8040802085842909569788 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (1134563147525000000000 : Int) * 8 < (3 : Int) * 8040802085842909569789 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15045901077328728709366 rfl
  have hBridge25 : q11EdgeS004G021082F03AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G021082F03AtanIndex]
theorem q11EdgeS004G021082F03AtanRatio_exact : (q11EdgeS004G021082F03AtanReduced - (q11EdgeS004G021082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS004G021082F03AtanReduced * ((q11EdgeS004G021082F03AtanIndex : Rat) / 4)) = q11EdgeS004G021082F03AtanRatio := by
  have hBridge1 : q11EdgeS004G021082F03AtanReduced = N3.frac (1134563147525000000000) (8040802085842909569789) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G021082F03AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G021082F03AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G021082F03AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G021082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8040802085842909569789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32163208343371638279156 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1134563147525000000000 : Int) * 4 - (1 : Int) * 8040802085842909569789) * (32163208343371638279156 : Int) = (-3502549495742909569789 : Int) * 8040802085842909569789 * 4 := rfl
  have hBridge16 : (q11EdgeS004G021082F03AtanReduced - ((q11EdgeS004G021082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (-3502549495742909569789) (32163208343371638279156) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8040802085842909569789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8040802085842909569789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1134563147525000000000 : Int) * (1 : Int) * (8040802085842909569789 : Int) = (283640786881250000000 : Int) * 8040802085842909569789 * 4 := rfl
  have hBridge22 : (q11EdgeS004G021082F03AtanReduced * ((q11EdgeS004G021082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (283640786881250000000) (8040802085842909569789) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (8040802085842909569789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8040802085842909569789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 8040802085842909569789 + (283640786881250000000 : Int) * 1) * (8040802085842909569789 : Int) = (8324442872724159569789 : Int) * 1 * 8040802085842909569789 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G021082F03AtanReduced * ((q11EdgeS004G021082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (8324442872724159569789) (8040802085842909569789) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (32163208343371638279156 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (8040802085842909569789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (33297771490896638279156 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8324442872724159569789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-3502549495742909569789 : Int) * 8040802085842909569789 * (33297771490896638279156 : Int) = (-3502549495742909569789 : Int) * 32163208343371638279156 * (8324442872724159569789 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G021082F03AtanReduced - ((q11EdgeS004G021082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G021082F03AtanReduced * ((q11EdgeS004G021082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-3502549495742909569789) (33297771490896638279156) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G021082F03AtanRatio = N3.frac (-3502549495742909569789) (33297771490896638279156) := rfl
  have hInt35 : (33297771490896638279156 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (33297771490896638279156 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-3502549495742909569789 : Int) * 33297771490896638279156 = (-3502549495742909569789 : Int) * 33297771490896638279156 := rfl
  have hBridge38 : ((q11EdgeS004G021082F03AtanReduced - ((q11EdgeS004G021082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G021082F03AtanReduced * ((q11EdgeS004G021082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G021082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G021082F03AtanDown_exact : rdn q11EdgeS004G021082F03AtanRatio = q11EdgeS004G021082F03AtanDown := by
  have hBridge1 : q11EdgeS004G021082F03AtanRatio = N3.frac (-3502549495742909569789) (33297771490896638279156) := rfl
  have hInt2 : 0 < (33297771490896638279156 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-115656205356 : Int) * 33297771490896638279156 ≤ (-3502549495742909569789 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18009397895045527500272 rfl
  have hInt4 : (-3502549495742909569789 : Int) * 1099511627776 < ((-115656205356 : Int)+1) * 33297771490896638279156 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15288373595851110778883 rfl
  have hBridge5 : (rdn q11EdgeS004G021082F03AtanRatio) = N3.frac (-115656205356) 1099511627776 := root129_rdn_cert (-115656205356 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G021082F03AtanDown = N3.frac (-28914051339) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-115656205356 : Int) * 274877906944 = (-28914051339 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G021082F03AtanRatio) = q11EdgeS004G021082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G021082F03AtanUp_exact : rup q11EdgeS004G021082F03AtanRatio = q11EdgeS004G021082F03AtanUp := by
  have hBridge1 : q11EdgeS004G021082F03AtanRatio = N3.frac (-3502549495742909569789) (33297771490896638279156) := rfl
  have hInt2 : 0 < (33297771490896638279156 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-115656205355 : Int)-1) * 33297771490896638279156 < (-3502549495742909569789 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18009397895045527500271 rfl
  have hInt4 : (-3502549495742909569789 : Int) * 1099511627776 ≤ (-115656205355 : Int) * 33297771490896638279156 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15288373595851110778884 rfl
  have hBridge5 : (rup q11EdgeS004G021082F03AtanRatio) = N3.frac (-115656205355) 1099511627776 := root129_rup_cert (-115656205355 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G021082F03AtanUp = N3.frac (-115656205355) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-115656205355 : Int) * 1099511627776 = (-115656205355 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G021082F03AtanRatio) = q11EdgeS004G021082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G021082F03AtanH0 : Rat := ((944636964679774187049041506944044577767642785659097382643139104291069233795708788584686240983794797933323121960220757 : Rat) / (385 * 2 ^ 380))
def q11EdgeS004G021082F03AtanH1 : Rat := ((12465489801781909798070583672048554432030910020324342365658016607441313156873051221787705840329 : Rat) / (1155 * 2 ^ 304))
def q11EdgeS004G021082F03AtanH2 : Rat := ((32954386515287136315674956087991793562689412645268369779085077365083237 : Rat) / (385 * 2 ^ 228))
def q11EdgeS004G021082F03AtanH3 : Rat := ((62263353132670913212860486100190234015433049175 : Rat) / (77 * 2 ^ 152))
def q11EdgeS004G021082F03AtanH4 : Rat := ((823612299701548608374207 : Rat) / (99 * 2 ^ 76))
def q11EdgeS004G021082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G021082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G021082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G021082F03AtanP1 : Rat := ((836022364834327692921 : Rat) / (1 * 2 ^ 76))
def q11EdgeS004G021082F03AtanP2 : Rat := ((698933394503181717069063669662878473512241 : Rat) / (1 * 2 ^ 152))
def q11EdgeS004G021082F03AtanP3 : Rat := ((584323949334234071166940505374334002001902558399186241382545961 : Rat) / (1 * 2 ^ 228))
def q11EdgeS004G021082F03AtanP4 : Rat := ((488507889951740246872848646471712215374245198747668094198751230390376793038376842081 : Rat) / (1 * 2 ^ 304))
def q11EdgeS004G021082F03AtanP5 : Rat := ((408403521397681387901723731039967901470814815114523182872317728940356467457495762175019943952034278608601 : Rat) / (1 * 2 ^ 380))
def q11EdgeS004G021082F03AtanP6 : Rat := ((341434477765556545820939843025600585069442414014305369386246665474658661829398522118695809173546087066060725508986614277413521 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS004G021082F03AtanH6_exact : hsum (-q11EdgeS004G021082F03AtanDown ^ 2) 6 0 = q11EdgeS004G021082F03AtanH6 := by
  have hBridge1 : q11EdgeS004G021082F03AtanDown = N3.frac (-28914051339) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-28914051339 : Int) * (-28914051339 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (836022364834327692921 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G021082F03AtanDown * q11EdgeS004G021082F03AtanDown) = N3.frac (836022364834327692921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082F03AtanDown ^ 2) = (q11EdgeS004G021082F03AtanDown * q11EdgeS004G021082F03AtanDown) := pow_two q11EdgeS004G021082F03AtanDown
  have hBridge8 : (q11EdgeS004G021082F03AtanDown ^ 2) = N3.frac (836022364834327692921) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G021082F03AtanDown ^ 2)) = N3.frac (-836022364834327692921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (836022364834327692921) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G021082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G021082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G021082F03AtanH5_exact : hsum (-q11EdgeS004G021082F03AtanDown ^ 2) 5 1 = q11EdgeS004G021082F03AtanH5 := by
  have hBridge1 : q11EdgeS004G021082F03AtanDown = N3.frac (-28914051339) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-28914051339 : Int) * (-28914051339 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (836022364834327692921 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G021082F03AtanDown * q11EdgeS004G021082F03AtanDown) = N3.frac (836022364834327692921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082F03AtanDown ^ 2) = (q11EdgeS004G021082F03AtanDown * q11EdgeS004G021082F03AtanDown) := pow_two q11EdgeS004G021082F03AtanDown
  have hBridge8 : (q11EdgeS004G021082F03AtanDown ^ 2) = N3.frac (836022364834327692921) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G021082F03AtanDown ^ 2)) = N3.frac (-836022364834327692921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (836022364834327692921) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G021082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G021082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-836022364834327692921 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G021082F03AtanDown ^ 2)) * q11EdgeS004G021082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G021082F03AtanDown ^ 2)) * q11EdgeS004G021082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G021082F03AtanDown ^ 2)) * q11EdgeS004G021082F03AtanH6)) = q11EdgeS004G021082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G021082F03AtanDown ^ 2) 5 0 q11EdgeS004G021082F03AtanH6 q11EdgeS004G021082F03AtanH5 q11EdgeS004G021082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_695974c2350266ec : q11EdgeS004G021082F03AtanH4 = N3.frac (823612299701548608374207) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G021082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082F03AtanH4_exact : hsum (-q11EdgeS004G021082F03AtanDown ^ 2) 4 2 = q11EdgeS004G021082F03AtanH4 := by
  have hBridge1 : q11EdgeS004G021082F03AtanDown = N3.frac (-28914051339) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-28914051339 : Int) * (-28914051339 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (836022364834327692921 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G021082F03AtanDown * q11EdgeS004G021082F03AtanDown) = N3.frac (836022364834327692921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082F03AtanDown ^ 2) = (q11EdgeS004G021082F03AtanDown * q11EdgeS004G021082F03AtanDown) := pow_two q11EdgeS004G021082F03AtanDown
  have hBridge8 : (q11EdgeS004G021082F03AtanDown ^ 2) = N3.frac (836022364834327692921) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G021082F03AtanDown ^ 2)) = N3.frac (-836022364834327692921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (836022364834327692921) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G021082F03AtanH4 = N3.frac (823612299701548608374207) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_695974c2350266ec
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G021082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-836022364834327692921 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-836022364834327692921 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G021082F03AtanDown ^ 2)) * q11EdgeS004G021082F03AtanH5) = N3.frac (-836022364834327692921) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-836022364834327692921 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (823612299701548608374207 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G021082F03AtanDown ^ 2)) * q11EdgeS004G021082F03AtanH5)) = N3.frac (823612299701548608374207) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (823612299701548608374207 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (823612299701548608374207 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G021082F03AtanDown ^ 2)) * q11EdgeS004G021082F03AtanH5)) = q11EdgeS004G021082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G021082F03AtanDown ^ 2) 4 1 q11EdgeS004G021082F03AtanH5 q11EdgeS004G021082F03AtanH4 q11EdgeS004G021082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_789ff014fd4e4480 : q11EdgeS004G021082F03AtanH3 = N3.frac (62263353132670913212860486100190234015433049175) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G021082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082F03AtanH3_exact : hsum (-q11EdgeS004G021082F03AtanDown ^ 2) 3 3 = q11EdgeS004G021082F03AtanH3 := by
  have hBridge1 : q11EdgeS004G021082F03AtanDown = N3.frac (-28914051339) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-28914051339 : Int) * (-28914051339 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (836022364834327692921 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G021082F03AtanDown * q11EdgeS004G021082F03AtanDown) = N3.frac (836022364834327692921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082F03AtanDown ^ 2) = (q11EdgeS004G021082F03AtanDown * q11EdgeS004G021082F03AtanDown) := pow_two q11EdgeS004G021082F03AtanDown
  have hBridge8 : (q11EdgeS004G021082F03AtanDown ^ 2) = N3.frac (836022364834327692921) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G021082F03AtanDown ^ 2)) = N3.frac (-836022364834327692921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (836022364834327692921) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G021082F03AtanH3 = N3.frac (62263353132670913212860486100190234015433049175) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_789ff014fd4e4480
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G021082F03AtanH4 = N3.frac (823612299701548608374207) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_695974c2350266ec
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-836022364834327692921 : Int) * (823612299701548608374207 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-76506478055903079100585222226793140772543183 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G021082F03AtanDown ^ 2)) * q11EdgeS004G021082F03AtanH4) = N3.frac (-76506478055903079100585222226793140772543183) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-76506478055903079100585222226793140772543183 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62263353132670913212860486100190234015433049175 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G021082F03AtanDown ^ 2)) * q11EdgeS004G021082F03AtanH4)) = N3.frac (62263353132670913212860486100190234015433049175) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62263353132670913212860486100190234015433049175 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62263353132670913212860486100190234015433049175 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G021082F03AtanDown ^ 2)) * q11EdgeS004G021082F03AtanH4)) = q11EdgeS004G021082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G021082F03AtanDown ^ 2) 3 2 q11EdgeS004G021082F03AtanH4 q11EdgeS004G021082F03AtanH3 q11EdgeS004G021082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e4c97fff7fdddb4c : q11EdgeS004G021082F03AtanH2 = N3.frac (32954386515287136315674956087991793562689412645268369779085077365083237) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G021082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082F03AtanH2_exact : hsum (-q11EdgeS004G021082F03AtanDown ^ 2) 2 4 = q11EdgeS004G021082F03AtanH2 := by
  have hBridge1 : q11EdgeS004G021082F03AtanDown = N3.frac (-28914051339) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-28914051339 : Int) * (-28914051339 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (836022364834327692921 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G021082F03AtanDown * q11EdgeS004G021082F03AtanDown) = N3.frac (836022364834327692921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082F03AtanDown ^ 2) = (q11EdgeS004G021082F03AtanDown * q11EdgeS004G021082F03AtanDown) := pow_two q11EdgeS004G021082F03AtanDown
  have hBridge8 : (q11EdgeS004G021082F03AtanDown ^ 2) = N3.frac (836022364834327692921) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G021082F03AtanDown ^ 2)) = N3.frac (-836022364834327692921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (836022364834327692921) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G021082F03AtanH2 = N3.frac (32954386515287136315674956087991793562689412645268369779085077365083237) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_e4c97fff7fdddb4c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G021082F03AtanH3 = N3.frac (62263353132670913212860486100190234015433049175) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_789ff014fd4e4480
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-836022364834327692921 : Int) * (62263353132670913212860486100190234015433049175 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-52053555728490382270961299843278285446309856660323103526914092390175 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G021082F03AtanDown ^ 2)) * q11EdgeS004G021082F03AtanH3) = N3.frac (-52053555728490382270961299843278285446309856660323103526914092390175) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-52053555728490382270961299843278285446309856660323103526914092390175 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (32954386515287136315674956087991793562689412645268369779085077365083237 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G021082F03AtanDown ^ 2)) * q11EdgeS004G021082F03AtanH3)) = N3.frac (32954386515287136315674956087991793562689412645268369779085077365083237) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (32954386515287136315674956087991793562689412645268369779085077365083237 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (32954386515287136315674956087991793562689412645268369779085077365083237 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G021082F03AtanDown ^ 2)) * q11EdgeS004G021082F03AtanH3)) = q11EdgeS004G021082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G021082F03AtanDown ^ 2) 2 3 q11EdgeS004G021082F03AtanH3 q11EdgeS004G021082F03AtanH2 q11EdgeS004G021082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_35984aa6271262ad : q11EdgeS004G021082F03AtanH1 = N3.frac (12465489801781909798070583672048554432030910020324342365658016607441313156873051221787705840329) (((1155 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G021082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082F03AtanH1_exact : hsum (-q11EdgeS004G021082F03AtanDown ^ 2) 1 5 = q11EdgeS004G021082F03AtanH1 := by
  have hBridge1 : q11EdgeS004G021082F03AtanDown = N3.frac (-28914051339) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-28914051339 : Int) * (-28914051339 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (836022364834327692921 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G021082F03AtanDown * q11EdgeS004G021082F03AtanDown) = N3.frac (836022364834327692921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082F03AtanDown ^ 2) = (q11EdgeS004G021082F03AtanDown * q11EdgeS004G021082F03AtanDown) := pow_two q11EdgeS004G021082F03AtanDown
  have hBridge8 : (q11EdgeS004G021082F03AtanDown ^ 2) = N3.frac (836022364834327692921) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G021082F03AtanDown ^ 2)) = N3.frac (-836022364834327692921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (836022364834327692921) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G021082F03AtanH1 = N3.frac (12465489801781909798070583672048554432030910020324342365658016607441313156873051221787705840329) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_35984aa6271262ad
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G021082F03AtanH2 = N3.frac (32954386515287136315674956087991793562689412645268369779085077365083237) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_e4c97fff7fdddb4c
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-836022364834327692921 : Int) * (32954386515287136315674956087991793562689412645268369779085077365083237 : Int) * (((385 * 2 ^ 304 : Nat) : Int) : Int) = (-27550604146174831114347256184405013348711761552608312753536186860558549889700962767340665277 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G021082F03AtanDown ^ 2)) * q11EdgeS004G021082F03AtanH2) = N3.frac (-27550604146174831114347256184405013348711761552608312753536186860558549889700962767340665277) (((385 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 304 : Nat) : Int) + (-27550604146174831114347256184405013348711761552608312753536186860558549889700962767340665277 : Int) * 3) * (((1155 * 2 ^ 304 : Nat) : Int) : Int) = (12465489801781909798070583672048554432030910020324342365658016607441313156873051221787705840329 : Int) * 3 * ((385 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G021082F03AtanDown ^ 2)) * q11EdgeS004G021082F03AtanH2)) = N3.frac (12465489801781909798070583672048554432030910020324342365658016607441313156873051221787705840329) (((1155 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (12465489801781909798070583672048554432030910020324342365658016607441313156873051221787705840329 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) = (12465489801781909798070583672048554432030910020324342365658016607441313156873051221787705840329 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G021082F03AtanDown ^ 2)) * q11EdgeS004G021082F03AtanH2)) = q11EdgeS004G021082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G021082F03AtanDown ^ 2) 1 4 q11EdgeS004G021082F03AtanH2 q11EdgeS004G021082F03AtanH1 q11EdgeS004G021082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f988293ecb171683 : q11EdgeS004G021082F03AtanH0 = N3.frac (944636964679774187049041506944044577767642785659097382643139104291069233795708788584686240983794797933323121960220757) (((385 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G021082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082F03AtanH0_exact : hsum (-q11EdgeS004G021082F03AtanDown ^ 2) 0 6 = q11EdgeS004G021082F03AtanH0 := by
  have hBridge1 : q11EdgeS004G021082F03AtanDown = N3.frac (-28914051339) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-28914051339 : Int) * (-28914051339 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (836022364834327692921 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G021082F03AtanDown * q11EdgeS004G021082F03AtanDown) = N3.frac (836022364834327692921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082F03AtanDown ^ 2) = (q11EdgeS004G021082F03AtanDown * q11EdgeS004G021082F03AtanDown) := pow_two q11EdgeS004G021082F03AtanDown
  have hBridge8 : (q11EdgeS004G021082F03AtanDown ^ 2) = N3.frac (836022364834327692921) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G021082F03AtanDown ^ 2)) = N3.frac (-836022364834327692921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (836022364834327692921) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G021082F03AtanH0 = N3.frac (944636964679774187049041506944044577767642785659097382643139104291069233795708788584686240983794797933323121960220757) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_f988293ecb171683
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G021082F03AtanH1 = N3.frac (12465489801781909798070583672048554432030910020324342365658016607441313156873051221787705840329) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_35984aa6271262ad
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-836022364834327692921 : Int) * (12465489801781909798070583672048554432030910020324342365658016607441313156873051221787705840329 : Int) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (-3473809420967968996422895465661129417088440536477427804366705748593446330942841752469540774373484673586364056537003 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G021082F03AtanDown ^ 2)) * q11EdgeS004G021082F03AtanH1) = N3.frac (-3473809420967968996422895465661129417088440536477427804366705748593446330942841752469540774373484673586364056537003) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 380 : Nat) : Int) + (-3473809420967968996422895465661129417088440536477427804366705748593446330942841752469540774373484673586364056537003 : Int) * 1) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (944636964679774187049041506944044577767642785659097382643139104291069233795708788584686240983794797933323121960220757 : Int) * 1 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G021082F03AtanDown ^ 2)) * q11EdgeS004G021082F03AtanH1)) = N3.frac (944636964679774187049041506944044577767642785659097382643139104291069233795708788584686240983794797933323121960220757) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (944636964679774187049041506944044577767642785659097382643139104291069233795708788584686240983794797933323121960220757 : Int) * ((385 * 2 ^ 380 : Nat) : Int) = (944636964679774187049041506944044577767642785659097382643139104291069233795708788584686240983794797933323121960220757 : Int) * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G021082F03AtanDown ^ 2)) * q11EdgeS004G021082F03AtanH1)) = q11EdgeS004G021082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G021082F03AtanDown ^ 2) 0 5 q11EdgeS004G021082F03AtanH1 q11EdgeS004G021082F03AtanH0 q11EdgeS004G021082F03AtanH1_exact hBridge33
theorem q11EdgeS004G021082F03AtanP0_exact : (q11EdgeS004G021082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G021082F03AtanP0 := by
  have hBridge1 : q11EdgeS004G021082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G021082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_1b29f9a13a372482 : q11EdgeS004G021082F03AtanP1 = N3.frac (836022364834327692921) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G021082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082F03AtanP1_exact : (q11EdgeS004G021082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G021082F03AtanP1 := by
  have hBridge1 : q11EdgeS004G021082F03AtanP1 = N3.frac (836022364834327692921) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_1b29f9a13a372482
  have hBridge2 : q11EdgeS004G021082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G021082F03AtanDown = N3.frac (-28914051339) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-28914051339 : Int) * (-28914051339 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (836022364834327692921 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G021082F03AtanDown * q11EdgeS004G021082F03AtanDown) = N3.frac (836022364834327692921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082F03AtanDown ^ 2) = (q11EdgeS004G021082F03AtanDown * q11EdgeS004G021082F03AtanDown) := pow_two q11EdgeS004G021082F03AtanDown
  have hBridge10 : (q11EdgeS004G021082F03AtanDown ^ 2) = N3.frac (836022364834327692921) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (836022364834327692921 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (836022364834327692921 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G021082F03AtanP0 * (q11EdgeS004G021082F03AtanDown ^ 2)) = N3.frac (836022364834327692921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (836022364834327692921 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (836022364834327692921 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G021082F03AtanP0 * (q11EdgeS004G021082F03AtanDown ^ 2)) = q11EdgeS004G021082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082F03AtanDown ^ 2) 0 q11EdgeS004G021082F03AtanP0 q11EdgeS004G021082F03AtanP1 q11EdgeS004G021082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_fa78529a89c62970 : q11EdgeS004G021082F03AtanP2 = N3.frac (698933394503181717069063669662878473512241) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G021082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082F03AtanP2_exact : (q11EdgeS004G021082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G021082F03AtanP2 := by
  have hBridge1 : q11EdgeS004G021082F03AtanP2 = N3.frac (698933394503181717069063669662878473512241) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_fa78529a89c62970
  have hBridge2 : q11EdgeS004G021082F03AtanP1 = N3.frac (836022364834327692921) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_1b29f9a13a372482
  have hBridge3 : q11EdgeS004G021082F03AtanDown = N3.frac (-28914051339) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-28914051339 : Int) * (-28914051339 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (836022364834327692921 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G021082F03AtanDown * q11EdgeS004G021082F03AtanDown) = N3.frac (836022364834327692921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082F03AtanDown ^ 2) = (q11EdgeS004G021082F03AtanDown * q11EdgeS004G021082F03AtanDown) := pow_two q11EdgeS004G021082F03AtanDown
  have hBridge10 : (q11EdgeS004G021082F03AtanDown ^ 2) = N3.frac (836022364834327692921) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (836022364834327692921 : Int) * (836022364834327692921 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (698933394503181717069063669662878473512241 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G021082F03AtanP1 * (q11EdgeS004G021082F03AtanDown ^ 2)) = N3.frac (698933394503181717069063669662878473512241) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (698933394503181717069063669662878473512241 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (698933394503181717069063669662878473512241 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G021082F03AtanP1 * (q11EdgeS004G021082F03AtanDown ^ 2)) = q11EdgeS004G021082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082F03AtanDown ^ 2) 1 q11EdgeS004G021082F03AtanP1 q11EdgeS004G021082F03AtanP2 q11EdgeS004G021082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_746cec181fad80ef : q11EdgeS004G021082F03AtanP3 = N3.frac (584323949334234071166940505374334002001902558399186241382545961) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G021082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082F03AtanP3_exact : (q11EdgeS004G021082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G021082F03AtanP3 := by
  have hBridge1 : q11EdgeS004G021082F03AtanP3 = N3.frac (584323949334234071166940505374334002001902558399186241382545961) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_746cec181fad80ef
  have hBridge2 : q11EdgeS004G021082F03AtanP2 = N3.frac (698933394503181717069063669662878473512241) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_fa78529a89c62970
  have hBridge3 : q11EdgeS004G021082F03AtanDown = N3.frac (-28914051339) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-28914051339 : Int) * (-28914051339 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (836022364834327692921 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G021082F03AtanDown * q11EdgeS004G021082F03AtanDown) = N3.frac (836022364834327692921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082F03AtanDown ^ 2) = (q11EdgeS004G021082F03AtanDown * q11EdgeS004G021082F03AtanDown) := pow_two q11EdgeS004G021082F03AtanDown
  have hBridge10 : (q11EdgeS004G021082F03AtanDown ^ 2) = N3.frac (836022364834327692921) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (698933394503181717069063669662878473512241 : Int) * (836022364834327692921 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (584323949334234071166940505374334002001902558399186241382545961 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G021082F03AtanP2 * (q11EdgeS004G021082F03AtanDown ^ 2)) = N3.frac (584323949334234071166940505374334002001902558399186241382545961) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (584323949334234071166940505374334002001902558399186241382545961 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (584323949334234071166940505374334002001902558399186241382545961 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G021082F03AtanP2 * (q11EdgeS004G021082F03AtanDown ^ 2)) = q11EdgeS004G021082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082F03AtanDown ^ 2) 2 q11EdgeS004G021082F03AtanP2 q11EdgeS004G021082F03AtanP3 q11EdgeS004G021082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_85b239b795d61dca : q11EdgeS004G021082F03AtanP4 = N3.frac (488507889951740246872848646471712215374245198747668094198751230390376793038376842081) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G021082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082F03AtanP4_exact : (q11EdgeS004G021082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G021082F03AtanP4 := by
  have hBridge1 : q11EdgeS004G021082F03AtanP4 = N3.frac (488507889951740246872848646471712215374245198747668094198751230390376793038376842081) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_85b239b795d61dca
  have hBridge2 : q11EdgeS004G021082F03AtanP3 = N3.frac (584323949334234071166940505374334002001902558399186241382545961) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_746cec181fad80ef
  have hBridge3 : q11EdgeS004G021082F03AtanDown = N3.frac (-28914051339) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-28914051339 : Int) * (-28914051339 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (836022364834327692921 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G021082F03AtanDown * q11EdgeS004G021082F03AtanDown) = N3.frac (836022364834327692921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082F03AtanDown ^ 2) = (q11EdgeS004G021082F03AtanDown * q11EdgeS004G021082F03AtanDown) := pow_two q11EdgeS004G021082F03AtanDown
  have hBridge10 : (q11EdgeS004G021082F03AtanDown ^ 2) = N3.frac (836022364834327692921) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (584323949334234071166940505374334002001902558399186241382545961 : Int) * (836022364834327692921 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (488507889951740246872848646471712215374245198747668094198751230390376793038376842081 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G021082F03AtanP3 * (q11EdgeS004G021082F03AtanDown ^ 2)) = N3.frac (488507889951740246872848646471712215374245198747668094198751230390376793038376842081) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (488507889951740246872848646471712215374245198747668094198751230390376793038376842081 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (488507889951740246872848646471712215374245198747668094198751230390376793038376842081 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G021082F03AtanP3 * (q11EdgeS004G021082F03AtanDown ^ 2)) = q11EdgeS004G021082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082F03AtanDown ^ 2) 3 q11EdgeS004G021082F03AtanP3 q11EdgeS004G021082F03AtanP4 q11EdgeS004G021082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_5d73d8de60bd1c84 : q11EdgeS004G021082F03AtanP5 = N3.frac (408403521397681387901723731039967901470814815114523182872317728940356467457495762175019943952034278608601) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G021082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082F03AtanP5_exact : (q11EdgeS004G021082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G021082F03AtanP5 := by
  have hBridge1 : q11EdgeS004G021082F03AtanP5 = N3.frac (408403521397681387901723731039967901470814815114523182872317728940356467457495762175019943952034278608601) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_5d73d8de60bd1c84
  have hBridge2 : q11EdgeS004G021082F03AtanP4 = N3.frac (488507889951740246872848646471712215374245198747668094198751230390376793038376842081) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_85b239b795d61dca
  have hBridge3 : q11EdgeS004G021082F03AtanDown = N3.frac (-28914051339) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-28914051339 : Int) * (-28914051339 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (836022364834327692921 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G021082F03AtanDown * q11EdgeS004G021082F03AtanDown) = N3.frac (836022364834327692921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082F03AtanDown ^ 2) = (q11EdgeS004G021082F03AtanDown * q11EdgeS004G021082F03AtanDown) := pow_two q11EdgeS004G021082F03AtanDown
  have hBridge10 : (q11EdgeS004G021082F03AtanDown ^ 2) = N3.frac (836022364834327692921) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (488507889951740246872848646471712215374245198747668094198751230390376793038376842081 : Int) * (836022364834327692921 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (408403521397681387901723731039967901470814815114523182872317728940356467457495762175019943952034278608601 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G021082F03AtanP4 * (q11EdgeS004G021082F03AtanDown ^ 2)) = N3.frac (408403521397681387901723731039967901470814815114523182872317728940356467457495762175019943952034278608601) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (408403521397681387901723731039967901470814815114523182872317728940356467457495762175019943952034278608601 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (408403521397681387901723731039967901470814815114523182872317728940356467457495762175019943952034278608601 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G021082F03AtanP4 * (q11EdgeS004G021082F03AtanDown ^ 2)) = q11EdgeS004G021082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082F03AtanDown ^ 2) 4 q11EdgeS004G021082F03AtanP4 q11EdgeS004G021082F03AtanP5 q11EdgeS004G021082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_5dd6c466ac017cef : q11EdgeS004G021082F03AtanP6 = N3.frac (341434477765556545820939843025600585069442414014305369386246665474658661829398522118695809173546087066060725508986614277413521) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS004G021082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082F03AtanP6_exact : (q11EdgeS004G021082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G021082F03AtanP6 := by
  have hBridge1 : q11EdgeS004G021082F03AtanP6 = N3.frac (341434477765556545820939843025600585069442414014305369386246665474658661829398522118695809173546087066060725508986614277413521) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_5dd6c466ac017cef
  have hBridge2 : q11EdgeS004G021082F03AtanP5 = N3.frac (408403521397681387901723731039967901470814815114523182872317728940356467457495762175019943952034278608601) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_5d73d8de60bd1c84
  have hBridge3 : q11EdgeS004G021082F03AtanDown = N3.frac (-28914051339) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-28914051339 : Int) * (-28914051339 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (836022364834327692921 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G021082F03AtanDown * q11EdgeS004G021082F03AtanDown) = N3.frac (836022364834327692921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082F03AtanDown ^ 2) = (q11EdgeS004G021082F03AtanDown * q11EdgeS004G021082F03AtanDown) := pow_two q11EdgeS004G021082F03AtanDown
  have hBridge10 : (q11EdgeS004G021082F03AtanDown ^ 2) = N3.frac (836022364834327692921) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (408403521397681387901723731039967901470814815114523182872317728940356467457495762175019943952034278608601 : Int) * (836022364834327692921 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (341434477765556545820939843025600585069442414014305369386246665474658661829398522118695809173546087066060725508986614277413521 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G021082F03AtanP5 * (q11EdgeS004G021082F03AtanDown ^ 2)) = N3.frac (341434477765556545820939843025600585069442414014305369386246665474658661829398522118695809173546087066060725508986614277413521) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (341434477765556545820939843025600585069442414014305369386246665474658661829398522118695809173546087066060725508986614277413521 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (341434477765556545820939843025600585069442414014305369386246665474658661829398522118695809173546087066060725508986614277413521 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G021082F03AtanP5 * (q11EdgeS004G021082F03AtanDown ^ 2)) = q11EdgeS004G021082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082F03AtanDown ^ 2) 5 q11EdgeS004G021082F03AtanP5 q11EdgeS004G021082F03AtanP6 q11EdgeS004G021082F03AtanP5_exact hBridge19
def q11EdgeS004G021082F03AtanSeries : QI := ⟨((-26828531809337271234560246202902127323886836442399796521461981467539112011818790710477883339357401962232405655791786369809224561668492193262859304334779 : Rat) / (5005 * 2 ^ 494)), ((-26828531809096848618799233577623101818141846761321473273780656183200984954062588417408639789790972807655583505255337723237874391632090077469749856668229 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS004G021082F03AtanShifted : QI := ⟨((3422107984944636874839754846732665387535208548686402083734035860670537532973647523485114123632211619897803754346281926843042371487876407374130979037018318919677322549 : Rat) / (477313995361328125 * 2 ^ 494)), ((3422107984967565362262029567405776487264912464482468837844630558084177570508964308688144659917645177806485014780842425428813077710003206781078575987375745301479611083 : Rat) / (477313995361328125 * 2 ^ 494))⟩
def q11EdgeS004G021082F03AtanPositive : QI := ⟨((34925820039795464004424858683411082746328751462986398195689588850402468767438453408504766692961639560837937453427518734018733085590226394627137734849189325618187937077 : Rat) / (477313995361328125 * 2 ^ 494)), ((34925820039818392491969198650133659011043337364213049304177306467378907090989786448261898678878267860377104120470147805383057962048780070187145621786068922843411962571 : Rat) / (477313995361328125 * 2 ^ 494))⟩
def q11EdgeS004G021082F03AtanValue : QI := ⟨((786492193441 : Rat) / 549755813888), ((393246096721 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_b9fe5569e64e5e31 : q11EdgeS004G021082F03AtanSeries.lo = N3.frac (-26828531809337271234560246202902127323886836442399796521461981467539112011818790710477883339357401962232405655791786369809224561668492193262859304334779) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G021082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7ae82ea4d49876b1 : q11EdgeS004G021082F03AtanSeries.hi = N3.frac (-26828531809096848618799233577623101818141846761321473273780656183200984954062588417408639789790972807655583505255337723237874391632090077469749856668229) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G021082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082F03AtanSeries_exact : atser q11EdgeS004G021082F03AtanRatio = q11EdgeS004G021082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G021082F03AtanRatio q11EdgeS004G021082F03AtanDown q11EdgeS004G021082F03AtanUp q11EdgeS004G021082F03AtanH0 q11EdgeS004G021082F03AtanP6 q11EdgeS004G021082F03AtanSeries
    q11EdgeS004G021082F03AtanDown_exact q11EdgeS004G021082F03AtanUp_exact q11EdgeS004G021082F03AtanH0_exact q11EdgeS004G021082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G021082F03AtanDown = N3.frac (-28914051339) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G021082F03AtanUp = N3.frac (-115656205355) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G021082F03AtanH0 = N3.frac (944636964679774187049041506944044577767642785659097382643139104291069233795708788584686240983794797933323121960220757) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_f988293ecb171683
  have hBridge7 : q11EdgeS004G021082F03AtanP6 = N3.frac (341434477765556545820939843025600585069442414014305369386246665474658661829398522118695809173546087066060725508986614277413521) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_5dd6c466ac017cef
  have hInt8 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-28914051339 : Int) * 1 < (0 : Int) * 274877906944 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28914051338 rfl
  have hBridge11 : q11EdgeS004G021082F03AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-28914051339 : Int) * (944636964679774187049041506944044577767642785659097382643139104291069233795708788584686240983794797933323121960220757 : Int) * (((385 * 2 ^ 418 : Nat) : Int) : Int) = (-27313281693468120539262975042522029921878201517560114674144251577590451025172517751031115121012368654485235847233581283671443623 : Int) * 274877906944 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G021082F03AtanDown * q11EdgeS004G021082F03AtanH0) = N3.frac (-27313281693468120539262975042522029921878201517560114674144251577590451025172517751031115121012368654485235847233581283671443623) (((385 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G021082F03AtanDown) = N3.frac (28914051339) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-28914051339) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (28914051339 : Int) * (341434477765556545820939843025600585069442414014305369386246665474658661829398522118695809173546087066060725508986614277413521 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (9872254019017955971774160522472816408006294838913718530857295006051839351636268528030697678168058722110643701858425871080924934326754619 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G021082F03AtanDown) * q11EdgeS004G021082F03AtanP6) = N3.frac (9872254019017955971774160522472816408006294838913718530857295006051839351636268528030697678168058722110643701858425871080924934326754619) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (9872254019017955971774160522472816408006294838913718530857295006051839351636268528030697678168058722110643701858425871080924934326754619 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (9872254019017955971774160522472816408006294838913718530857295006051839351636268528030697678168058722110643701858425871080924934326754619 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G021082F03AtanDown) * q11EdgeS004G021082F03AtanP6) / (13 : Rat)) = N3.frac (9872254019017955971774160522472816408006294838913718530857295006051839351636268528030697678168058722110643701858425871080924934326754619) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-27313281693468120539262975042522029921878201517560114674144251577590451025172517751031115121012368654485235847233581283671443623 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (9872254019017955971774160522472816408006294838913718530857295006051839351636268528030697678168058722110643701858425871080924934326754619 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (-26828531809337271234560246202902127323886836442399796521461981467539112011818790710477883339357401962232405655791786369809224561668492193262859304334779 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G021082F03AtanDown * q11EdgeS004G021082F03AtanH0) - (((-q11EdgeS004G021082F03AtanDown) * q11EdgeS004G021082F03AtanP6) / (13 : Rat))) = N3.frac (-26828531809337271234560246202902127323886836442399796521461981467539112011818790710477883339357401962232405655791786369809224561668492193262859304334779) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-27313281693468120539262975042522029921878201517560114674144251577590451025172517751031115121012368654485235847233581283671443623 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (9872254019017955971774160522472816408006294838913718530857295006051839351636268528030697678168058722110643701858425871080924934326754619 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (-26828531809329669598965602376803861220284532373765631674436017904270351894664130794177123412590818325020216250575761174158793573747759881063427703278149 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G021082F03AtanDown * q11EdgeS004G021082F03AtanH0) + (((-q11EdgeS004G021082F03AtanDown) * q11EdgeS004G021082F03AtanP6) / (13 : Rat))) = N3.frac (-26828531809329669598965602376803861220284532373765631674436017904270351894664130794177123412590818325020216250575761174158793573747759881063427703278149) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-115656205355 : Int) * 274877906944 - (-28914051339 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge44 : (q11EdgeS004G021082F03AtanUp - q11EdgeS004G021082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-26828531809329669598965602376803861220284532373765631674436017904270351894664130794177123412590818325020216250575761174158793573747759881063427703278149 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 494 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (-26828531809096848618799233577623101818141846761321473273780656183200984954062588417408639789790972807655583505255337723237874391632090077469749856668229 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G021082F03AtanDown * q11EdgeS004G021082F03AtanH0) + (((-q11EdgeS004G021082F03AtanDown) * q11EdgeS004G021082F03AtanP6) / (13 : Rat))) + (q11EdgeS004G021082F03AtanUp - q11EdgeS004G021082F03AtanDown)) = N3.frac (-26828531809096848618799233577623101818141846761321473273780656183200984954062588417408639789790972807655583505255337723237874391632090077469749856668229) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G021082F03AtanSeries.lo = N3.frac (-26828531809337271234560246202902127323886836442399796521461981467539112011818790710477883339357401962232405655791786369809224561668492193262859304334779) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b9fe5569e64e5e31
  have hBridge53 : q11EdgeS004G021082F03AtanSeries.hi = N3.frac (-26828531809096848618799233577623101818141846761321473273780656183200984954062588417408639789790972807655583505255337723237874391632090077469749856668229) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7ae82ea4d49876b1
  have hInt54 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-26828531809337271234560246202902127323886836442399796521461981467539112011818790710477883339357401962232405655791786369809224561668492193262859304334779 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (-26828531809337271234560246202902127323886836442399796521461981467539112011818790710477883339357401962232405655791786369809224561668492193262859304334779 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G021082F03AtanDown * q11EdgeS004G021082F03AtanH0) - (((-q11EdgeS004G021082F03AtanDown) * q11EdgeS004G021082F03AtanP6) / (13 : Rat))) = q11EdgeS004G021082F03AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-26828531809096848618799233577623101818141846761321473273780656183200984954062588417408639789790972807655583505255337723237874391632090077469749856668229 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (-26828531809096848618799233577623101818141846761321473273780656183200984954062588417408639789790972807655583505255337723237874391632090077469749856668229 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G021082F03AtanDown * q11EdgeS004G021082F03AtanH0) + (((-q11EdgeS004G021082F03AtanDown) * q11EdgeS004G021082F03AtanP6) / (13 : Rat))) + (q11EdgeS004G021082F03AtanUp - q11EdgeS004G021082F03AtanDown)) = q11EdgeS004G021082F03AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_f81775cb4f5bf318 : q11EdgeS004G021082F03AtanShifted.lo = N3.frac (3422107984944636874839754846732665387535208548686402083734035860670537532973647523485114123632211619897803754346281926843042371487876407374130979037018318919677322549) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G021082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_dd0f2acd443e99c9 : q11EdgeS004G021082F03AtanShifted.hi = N3.frac (3422107984967565362262029567405776487264912464482468837844630558084177570508964308688144659917645177806485014780842425428813077710003206781078575987375745301479611083) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G021082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082F03AtanShifted_exact : atanS q11EdgeS004G021082F03AtanReduced = q11EdgeS004G021082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G021082F03AtanReduced q11EdgeS004G021082F03AtanRatio q11EdgeS004G021082F03AtanIndex q11EdgeS004G021082F03AtanSeries q11EdgeS004G021082F03AtanShifted
    q11EdgeS004G021082F03AtanIndex_exact q11EdgeS004G021082F03AtanRatio_exact q11EdgeS004G021082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G021082F03AtanSeries.lo = N3.frac (-26828531809337271234560246202902127323886836442399796521461981467539112011818790710477883339357401962232405655791786369809224561668492193262859304334779) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b9fe5569e64e5e31
  have hBridge9 : q11EdgeS004G021082F03AtanSeries.hi = N3.frac (-26828531809096848618799233577623101818141846761321473273780656183200984954062588417408639789790972807655583505255337723237874391632090077469749856668229) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7ae82ea4d49876b1
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (-26828531809337271234560246202902127323886836442399796521461981467539112011818790710477883339357401962232405655791786369809224561668492193262859304334779 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (3422107984944636874839754846732665387535208548686402083734035860670537532973647523485114123632211619897803754346281926843042371487876407374130979037018318919677322549 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G021082F03AtanSeries.lo) = N3.frac (3422107984944636874839754846732665387535208548686402083734035860670537532973647523485114123632211619897803754346281926843042371487876407374130979037018318919677322549) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (-26828531809096848618799233577623101818141846761321473273780656183200984954062588417408639789790972807655583505255337723237874391632090077469749856668229 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (3422107984967565362262029567405776487264912464482468837844630558084177570508964308688144659917645177806485014780842425428813077710003206781078575987375745301479611083 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G021082F03AtanSeries.hi) = N3.frac (3422107984967565362262029567405776487264912464482468837844630558084177570508964308688144659917645177806485014780842425428813077710003206781078575987375745301479611083) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G021082F03AtanShifted.lo = N3.frac (3422107984944636874839754846732665387535208548686402083734035860670537532973647523485114123632211619897803754346281926843042371487876407374130979037018318919677322549) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f81775cb4f5bf318
  have hBridge21 : q11EdgeS004G021082F03AtanShifted.hi = N3.frac (3422107984967565362262029567405776487264912464482468837844630558084177570508964308688144659917645177806485014780842425428813077710003206781078575987375745301479611083) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_dd0f2acd443e99c9
  have hInt22 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (3422107984944636874839754846732665387535208548686402083734035860670537532973647523485114123632211619897803754346281926843042371487876407374130979037018318919677322549 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (3422107984944636874839754846732665387535208548686402083734035860670537532973647523485114123632211619897803754346281926843042371487876407374130979037018318919677322549 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G021082F03AtanSeries.lo) = q11EdgeS004G021082F03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (3422107984967565362262029567405776487264912464482468837844630558084177570508964308688144659917645177806485014780842425428813077710003206781078575987375745301479611083 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (3422107984967565362262029567405776487264912464482468837844630558084177570508964308688144659917645177806485014780842425428813077710003206781078575987375745301479611083 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G021082F03AtanSeries.hi) = q11EdgeS004G021082F03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G021082F03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_ad17ac260a4249ee : q11EdgeS004G021082F03AtanPositive.lo = N3.frac (34925820039795464004424858683411082746328751462986398195689588850402468767438453408504766692961639560837937453427518734018733085590226394627137734849189325618187937077) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G021082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4b1f8aeaa3c5c089 : q11EdgeS004G021082F03AtanPositive.hi = N3.frac (34925820039818392491969198650133659011043337364213049304177306467378907090989786448261898678878267860377104120470147805383057962048780070187145621786068922843411962571) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G021082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082F03AtanPositive_exact : atanP q11EdgeS004G021082F03AtanMagnitude = q11EdgeS004G021082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G021082F03AtanMagnitude q11EdgeS004G021082F03AtanReduced q11EdgeS004G021082F03AtanShifted q11EdgeS004G021082F03AtanPositive
    q11EdgeS004G021082F03AtanReduced_exact q11EdgeS004G021082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G021082F03AtanMagnitude = N3.frac (8040802085842909569789) (1134563147525000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1134563147525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1134563147524999999999 rfl
  have hInt7 : (1 : Int) * 1134563147525000000000 < (8040802085842909569789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6906238938317909569788 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G021082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G021082F03AtanShifted.lo = N3.frac (3422107984944636874839754846732665387535208548686402083734035860670537532973647523485114123632211619897803754346281926843042371487876407374130979037018318919677322549) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f81775cb4f5bf318
  have hBridge24 : q11EdgeS004G021082F03AtanShifted.hi = N3.frac (3422107984967565362262029567405776487264912464482468837844630558084177570508964308688144659917645177806485014780842425428813077710003206781078575987375745301479611083) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_dd0f2acd443e99c9
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) - (3422107984967565362262029567405776487264912464482468837844630558084177570508964308688144659917645177806485014780842425428813077710003206781078575987375745301479611083 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (34925820039795464004424858683411082746328751462986398195689588850402468767438453408504766692961639560837937453427518734018733085590226394627137734849189325618187937077 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G021082F03AtanShifted.hi) = N3.frac (34925820039795464004424858683411082746328751462986398195689588850402468767438453408504766692961639560837937453427518734018733085590226394627137734849189325618187937077) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) - (3422107984944636874839754846732665387535208548686402083734035860670537532973647523485114123632211619897803754346281926843042371487876407374130979037018318919677322549 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (34925820039818392491969198650133659011043337364213049304177306467378907090989786448261898678878267860377104120470147805383057962048780070187145621786068922843411962571 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G021082F03AtanShifted.lo) = N3.frac (34925820039818392491969198650133659011043337364213049304177306467378907090989786448261898678878267860377104120470147805383057962048780070187145621786068922843411962571) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G021082F03AtanPositive.lo = N3.frac (34925820039795464004424858683411082746328751462986398195689588850402468767438453408504766692961639560837937453427518734018733085590226394627137734849189325618187937077) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ad17ac260a4249ee
  have hBridge46 : q11EdgeS004G021082F03AtanPositive.hi = N3.frac (34925820039818392491969198650133659011043337364213049304177306467378907090989786448261898678878267860377104120470147805383057962048780070187145621786068922843411962571) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4b1f8aeaa3c5c089
  have hInt47 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (34925820039795464004424858683411082746328751462986398195689588850402468767438453408504766692961639560837937453427518734018733085590226394627137734849189325618187937077 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (34925820039795464004424858683411082746328751462986398195689588850402468767438453408504766692961639560837937453427518734018733085590226394627137734849189325618187937077 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G021082F03AtanShifted.hi) = q11EdgeS004G021082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (34925820039818392491969198650133659011043337364213049304177306467378907090989786448261898678878267860377104120470147805383057962048780070187145621786068922843411962571 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (34925820039818392491969198650133659011043337364213049304177306467378907090989786448261898678878267860377104120470147805383057962048780070187145621786068922843411962571 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G021082F03AtanShifted.lo) = q11EdgeS004G021082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G021082F03AtanValue_exact : atanI q11EdgeS004G021082F03AtanArgument = q11EdgeS004G021082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G021082F03AtanArgument q11EdgeS004G021082F03AtanMagnitude q11EdgeS004G021082F03AtanPositive q11EdgeS004G021082F03AtanValue
    q11EdgeS004G021082F03AtanMagnitude_exact q11EdgeS004G021082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G021082F03AtanArgument = N3.frac (8040802085842909569789) (1134563147525000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1134563147525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1134563147524999999999 rfl
  have hInt7 : (0 : Int) * 1134563147525000000000 ≤ (8040802085842909569789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8040802085842909569789 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G021082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G021082F03AtanPositive.lo = N3.frac (34925820039795464004424858683411082746328751462986398195689588850402468767438453408504766692961639560837937453427518734018733085590226394627137734849189325618187937077) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ad17ac260a4249ee
  have hBridge10 : q11EdgeS004G021082F03AtanPositive.hi = N3.frac (34925820039818392491969198650133659011043337364213049304177306467378907090989786448261898678878267860377104120470147805383057962048780070187145621786068922843411962571) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4b1f8aeaa3c5c089
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1572984386882 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) ≤ (34925820039795464004424858683411082746328751462986398195689588850402468767438453408504766692961639560837937453427518734018733085590226394627137734849189325618187937077 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 23464688054078707345170350398452281970303009261208703336337177904801156126713846145117670605353066398530760064054594528436763344964404432369925540457516167019733450752 rfl
  have hInt13 : (34925820039795464004424858683411082746328751462986398195689588850402468767438453408504766692961639560837937453427518734018733085590226394627137734849189325618187937077 : Int) * 1099511627776 < ((1572984386882 : Int)+1) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 948361155814325651806046687664588905121574651350953866866073006019133799525102180979410716260648157180073983230780702175294652340029736314421851542483832980266549247 rfl
  have hBridge14 : (rdn q11EdgeS004G021082F03AtanPositive.lo) = N3.frac (1572984386882) 1099511627776 := root129_rdn_cert (1572984386882 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1572984386884 : Int)-1) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) < (34925820039818392491969198650133659011043337364213049304177306467378907090989786448261898678878267860377104120470147805383057962048780070187145621786068922843411962571 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 24261777506504652134867453936971627402373540755214212877929319560775613838529211359488078335595404589421628255137333348059159361312030397052230659686837324190995972095 rfl
  have hInt17 : (34925820039818392491969198650133659011043337364213049304177306467378907090989786448261898678878267860377104120470147805383057962048780070187145621786068922843411962571 : Int) * 1099511627776 ≤ (1572984386884 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 151271703388380862108943149145243473051043157345444325273931350044676087709736966609002986018309966289205792148041882552898635992403771632116732313162675809004027904 rfl
  have hBridge18 : (rup q11EdgeS004G021082F03AtanPositive.hi) = N3.frac (1572984386884) 1099511627776 := root129_rup_cert (1572984386884 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G021082F03AtanValue.lo = N3.frac (786492193441) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G021082F03AtanValue.hi = N3.frac (393246096721) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1572984386882 : Int) * 549755813888 = (786492193441 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G021082F03AtanPositive.lo) = q11EdgeS004G021082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1572984386884 : Int) * 274877906944 = (393246096721 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G021082F03AtanPositive.hi) = q11EdgeS004G021082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G021082F03 : EV := ⟨⟨((2833729601379 : Rat) / 549755813888), ((2833729601383 : Rat) / 549755813888)⟩, ⟨((3794037267407 : Rat) / 2199023255552), ((3794037267409 : Rat) / 2199023255552)⟩, ⟨((786492193441 : Rat) / 549755813888), ((393246096721 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS004G021082F03AtU_exact : edge q11EdgeS004G021082F03U q11EdgeS004G021082Y = q11EdgeS004G021082F03 := by
  refine q11Edge082_exact q11EdgeS004G021082F03U q11EdgeS004G021082Y q11EdgeS004G021082F03LogArgument q11EdgeS004G021082F03AtanArgument q11EdgeS004G021082F03LogValue q11EdgeS004G021082F03AtanValue q11EdgeS004G021082F03
    q11EdgeS004G021082F03LogArgument_exact q11EdgeS004G021082F03AtanArgument_exact q11EdgeS004G021082F03LogValue_exact q11EdgeS004G021082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G021082F03U = N3.frac (8040802085842909569789) (1446370555210134805000) := rfl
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
  have hInt18 : (0 : Int) * 1446370555210134805000 ≤ (8040802085842909569789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8040802085842909569789 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G021082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (289274111042026961 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 289274111042026960 rfl
  have hInt22 : (0 : Int) * 289274111042026961 ≤ (226912629505000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 226912629505000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G021082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G021082F03LogValue.lo = N3.frac (3794037267407) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G021082F03LogValue.hi = N3.frac (3794037267409) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3794037267407 : Int) * (2199023255552 : Int) = (3794037267407 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082F03LogValue.lo) = N3.frac (3794037267407) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3794037267409 : Int) * (2199023255552 : Int) = (3794037267409 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082F03LogValue.hi) = N3.frac (3794037267409) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G021082F03AtanValue.lo = N3.frac (786492193441) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G021082F03AtanValue.hi = N3.frac (393246096721) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3794037267407 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1595014011855 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082F03LogValue.lo) - (1 : Rat)) = N3.frac (1595014011855) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1446370555210134805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (636120497410548878871176937472000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8040802085842909569789 : Int) * (1595014011855 : Int) * (636120497410548878871176937472000 : Int) = (2565038398694470258443024999169719 : Int) * 1446370555210134805000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G021082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082F03LogValue.lo) - (1 : Rat))) = N3.frac (2565038398694470258443024999169719) (636120497410548878871176937472000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (289274111042026961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2484845693009956558090534912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (226912629505000000 : Int) * (786492193441 : Int) * (2484845693009956558090534912 : Int) = (2788515807794569126198515625 : Int) * 289274111042026961 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G021082Y * q11EdgeS004G021082F03AtanValue.lo) = N3.frac (2788515807794569126198515625) (2484845693009956558090534912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (636120497410548878871176937472000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2484845693009956558090534912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (636120497410548878871176937472000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((2565038398694470258443024999169719 : Int) * 2484845693009956558090534912 + (2788515807794569126198515625 : Int) * 636120497410548878871176937472000) * (636120497410548878871176937472000 : Int) = (3278898445489879954749844999169719 : Int) * 636120497410548878871176937472000 * 2484845693009956558090534912 := rfl
  have hBridge57 : ((q11EdgeS004G021082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G021082Y * q11EdgeS004G021082F03AtanValue.lo)) = N3.frac (3278898445489879954749844999169719) (636120497410548878871176937472000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3794037267409 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1595014011857 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082F03LogValue.hi) - (1 : Rat)) = N3.frac (1595014011857) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1446370555210134805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (3180602487052744394355884687360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (8040802085842909569789 : Int) * (1595014011857 : Int) * (3180602487052744394355884687360000 : Int) = (12825191993488432896386810814988173 : Int) * 1446370555210134805000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G021082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082F03LogValue.hi) - (1 : Rat))) = N3.frac (12825191993488432896386810814988173) (3180602487052744394355884687360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (289274111042026961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1242422846504978279045267456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (226912629505000000 : Int) * (393246096721 : Int) * (1242422846504978279045267456 : Int) = (1394257903899057318017265625 : Int) * 289274111042026961 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS004G021082Y * q11EdgeS004G021082F03AtanValue.hi) = N3.frac (1394257903899057318017265625) (1242422846504978279045267456) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (3180602487052744394355884687360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1242422846504978279045267456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (888188351592500529001922560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((12825191993488432896386810814988173 : Int) * 1242422846504978279045267456 + (1394257903899057318017265625 : Int) * 3180602487052744394355884687360000) * (888188351592500529001922560000 : Int) = (4578188279103607827565208270033 : Int) * 3180602487052744394355884687360000 * 1242422846504978279045267456 := rfl
  have hBridge77 : ((q11EdgeS004G021082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G021082Y * q11EdgeS004G021082F03AtanValue.hi)) = N3.frac (4578188279103607827565208270033) (888188351592500529001922560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (636120497410548878871176937472000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5667459202758 : Int) * 636120497410548878871176937472000 ≤ (3278898445489879954749844999169719 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 362162315404140890573970230738944 rfl
  have hInt80 : (3278898445489879954749844999169719 : Int) * 1099511627776 < ((5667459202758 : Int)+1) * 636120497410548878871176937472000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 273958182006407988297206706733055 rfl
  have hBridge81 : (rdn ((q11EdgeS004G021082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G021082Y * q11EdgeS004G021082F03AtanValue.lo))) = N3.frac (5667459202758) 1099511627776 := root129_rdn_cert (5667459202758 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (888188351592500529001922560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5667459202766 : Int)-1) * 888188351592500529001922560000 < (4578188279103607827565208270033 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 619482390480474718572912836607 rfl
  have hInt84 : (4578188279103607827565208270033 : Int) * 1099511627776 ≤ (5667459202766 : Int) * 888188351592500529001922560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 268705961112025810429009723392 rfl
  have hBridge85 : (rup ((q11EdgeS004G021082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G021082Y * q11EdgeS004G021082F03AtanValue.hi))) = N3.frac (5667459202766) 1099511627776 := root129_rup_cert (5667459202766 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G021082F03.g.lo = N3.frac (2833729601379) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5667459202758 : Int) * 549755813888 = (2833729601379 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G021082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G021082Y * q11EdgeS004G021082F03AtanValue.lo))) = q11EdgeS004G021082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G021082F03.g.hi = N3.frac (2833729601383) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5667459202766 : Int) * 549755813888 = (2833729601383 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G021082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G021082Y * q11EdgeS004G021082F03AtanValue.hi))) = q11EdgeS004G021082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G021082F03.l.lo = N3.frac (3794037267407) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3794037267407 : Int) * 2199023255552 = (3794037267407 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082F03LogValue.lo) = q11EdgeS004G021082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G021082F03.l.hi = N3.frac (3794037267409) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3794037267409 : Int) * 2199023255552 = (3794037267409 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082F03LogValue.hi) = q11EdgeS004G021082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G021082F03.a.lo = N3.frac (786492193441) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (786492193441 : Int) * 549755813888 = (786492193441 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G021082F03AtanValue.lo = q11EdgeS004G021082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G021082F03.a.hi = N3.frac (393246096721) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (393246096721 : Int) * 274877906944 = (393246096721 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS004G021082F03AtanValue.hi = q11EdgeS004G021082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G021082F03_exact : edge (q11EdgeS004G021082X + frequencyEdge 3) q11EdgeS004G021082Y = q11EdgeS004G021082F03 := by
  rw [q11EdgeS004G021082F03U_exact]
  exact q11EdgeS004G021082F03AtU_exact

end Li2Lean.P0.Q11Data
end
